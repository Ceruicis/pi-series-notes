import Lean360.BoxStokes
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Set
open scoped ENNReal

namespace Lean360

noncomputable def squareRadius (x : Coordinates 4) : ℝ := ∑ i, x i ^ 2

theorem squareRadius_nonneg (x : Coordinates 4) : 0 ≤ squareRadius x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

noncomputable def radialKernel (x : Coordinates 4) : ℝ :=
  (1 + squareRadius x) ^ (-(5 / 2) : ℝ)

theorem radialKernel_nonneg (x : Coordinates 4) : 0 ≤ radialKernel x :=
  Real.rpow_nonneg (by linarith [squareRadius_nonneg x]) _

theorem continuous_radialKernel : Continuous radialKernel := by
  have hc : Continuous (fun x : Coordinates 4 => 1 + squareRadius x) := by
    unfold squareRadius
    fun_prop
  exact hc.rpow_const (fun x => Or.inl (by linarith [squareRadius_nonneg x]))

private noncomputable def gaussian4 (t : ℝ) (x : Coordinates 4) : ℝ :=
  Real.exp (-t * squareRadius x)

private theorem integral_gaussian4 {t : ℝ} (ht : 0 < t) :
    (∫ x : Coordinates 4, gaussian4 t x) = (Real.pi / t) ^ 2 := by
  have h (x : Coordinates 4) : gaussian4 t x = ∏ i, Real.exp (-t * x i ^ 2) := by
    rw [gaussian4, squareRadius, Finset.mul_sum, Real.exp_sum]
  simp_rw [h]
  have he := integral_fintype_prod_volume_eq_pow (ι := Fin 4)
    (fun y : ℝ => Real.exp (-t * y ^ 2))
  rw [Fintype.card_fin, integral_gaussian] at he
  refine he.trans ?_
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]

private theorem lintegral_gaussian4 {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Coordinates 4, ENNReal.ofReal (gaussian4 t x)) =
      ENNReal.ofReal ((Real.pi / t) ^ 2) := by
  have hI := integral_gaussian4 ht
  have hi : Integrable (gaussian4 t) := by
    by_contra hh
    rw [integral_undef hh] at hI
    exact (ne_of_gt (by positivity : 0 < (Real.pi / t) ^ 2)) hI.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)), hI]

private noncomputable def gammaKernel (x : Coordinates 4) (t : ℝ) : ℝ :=
  t ^ (3 / 2 : ℝ) * Real.exp (-( (1 + squareRadius x) * t))

private theorem lintegral_gammaKernel_time (x : Coordinates 4) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gammaKernel x t)) =
      ENNReal.ofReal (Real.Gamma (5 / 2) * radialKernel x) := by
  have hx : 0 < 1 + squareRadius x := by linarith [squareRadius_nonneg x]
  have hInt : IntegrableOn (gammaKernel x) (Ioi (0 : ℝ)) := by
    unfold gammaKernel
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3 / 2)
        (b := 1 + squareRadius x) (by norm_num) le_rfl hx
  have hAE : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] gammaKernel x :=
    (ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hAE]
  congr 1
  unfold gammaKernel radialKernel
  rw [show (3 / 2 : ℝ) = 5 / 2 - 1 by norm_num,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hx, one_div,
    Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, mul_comm]

private theorem lintegral_gammaKernel_space {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Coordinates 4, ENNReal.ofReal (gammaKernel x t)) =
      ENNReal.ofReal (Real.pi ^ 2 * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-t))) := by
  have hfac (x : Coordinates 4) :
      gammaKernel x t = (t ^ (3 / 2 : ℝ) * Real.exp (-t)) * gaussian4 t x := by
    unfold gammaKernel gaussian4
    rw [show -( (1 + squareRadius x) * t) = -t + -t * squareRadius x by ring, Real.exp_add, mul_assoc]
  have hpow : t ^ (3 / 2 : ℝ) / t ^ 2 = t ^ (1 / 2 - 1 : ℝ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht]
    norm_num
  simp_rw [hfac, ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ (3 / 2 : ℝ) * Real.exp (-t))]
  rw [lintegral_const_mul _ (by unfold gaussian4 squareRadius; fun_prop), lintegral_gaussian4 ht,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← hpow, div_pow]
  ring

private theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem lintegral_radialKernel :
    (∫⁻ x : Coordinates 4, ENNReal.ofReal (radialKernel x)) =
      ENNReal.ofReal (4 * Real.pi ^ 2 / 3) := by
  have hgamma : 0 < Real.Gamma (5 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hm (x : Coordinates 4) : Measurable (fun x => ENNReal.ofReal (radialKernel x)) :=
    continuous_radialKernel.measurable.ennreal_ofReal
  have hF : Measurable (Function.uncurry (fun x : Coordinates 4 => fun t : ℝ =>
      ENNReal.ofReal (gammaKernel x t))) := by
    unfold Function.uncurry gammaKernel squareRadius
    fun_prop
  have hswap : ENNReal.ofReal (Real.Gamma (5 / 2)) *
      (∫⁻ x : Coordinates 4, ENNReal.ofReal (radialKernel x)) =
        ENNReal.ofReal (Real.pi ^ 2 * Real.sqrt Real.pi) := by
    calc
      _ = ∫⁻ x : Coordinates 4, ENNReal.ofReal (Real.Gamma (5 / 2) * radialKernel x) := by
        rw [← lintegral_const_mul _ (hm 0)]
        simp_rw [ENNReal.ofReal_mul hgamma.le]
      _ = ∫⁻ x : Coordinates 4, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gammaKernel x t) :=
        lintegral_congr (fun x => (lintegral_gammaKernel_time x).symm)
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Coordinates 4, ENNReal.ofReal (gammaKernel x t) :=
        lintegral_lintegral_swap hF.aemeasurable
      _ = ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.pi ^ 2 * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-t))) :=
        lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
          (fun t ht => lintegral_gammaKernel_space ht))
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul (sq_nonneg Real.pi)]
        rw [lintegral_const_mul _ (by fun_prop)]
        have hi : IntegrableOn (fun t : ℝ => t ^ (1 / 2 - 1 : ℝ) * Real.exp (-t)) (Ioi 0) := by
          simpa [Real.rpow_one] using
            integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (1 / 2 - 1 : ℝ)) (by norm_num) le_rfl
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          ((ae_restrict_mem measurableSet_Ioi).mono
            (fun t ht => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))]
        rw [show (fun t : ℝ => t ^ (1 / 2 - 1 : ℝ) * Real.exp (-t)) =
            (fun t : ℝ => t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(1 * t))) by simp,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) zero_lt_one,
          Real.Gamma_one_half_eq, ← ENNReal.ofReal_mul (sq_nonneg Real.pi)]
        simpa only [one_div, inv_one, Real.one_rpow, one_mul] using
          ENNReal.ofReal_mul (q := Real.sqrt Real.pi) (sq_nonneg Real.pi)
  have he : ENNReal.ofReal (Real.Gamma (5 / 2)) * ENNReal.ofReal (4 * Real.pi ^ 2 / 3) =
      ENNReal.ofReal (Real.pi ^ 2 * Real.sqrt Real.pi) := by
    rw [← ENNReal.ofReal_mul hgamma.le, gamma_five_halves]
    congr 1
    ring
  apply (ENNReal.mul_left_inj (c := ENNReal.ofReal (Real.Gamma (5 / 2)))
    (by positivity) ENNReal.ofReal_ne_top).mp
  simpa only [mul_comm] using hswap.trans he.symm

theorem integral_radialKernel :
    (∫ x : Coordinates 4, radialKernel x) = 4 * Real.pi ^ 2 / 3 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall radialKernel_nonneg)
    continuous_radialKernel.aestronglyMeasurable, lintegral_radialKernel,
    ENNReal.toReal_ofReal (by positivity)]

end Lean360
