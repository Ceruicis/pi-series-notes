import Lean360.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory

namespace Lean360

noncomputable def circleArgument (x : ℝ) : ℝ := 4 * Real.sin x ^ 2

theorem circleArgument_nonneg (x : ℝ) : 0 ≤ circleArgument x := by
  unfold circleArgument
  positivity

theorem circleArgument_le (x : ℝ) : circleArgument x ≤ 4 := by
  unfold circleArgument
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

private theorem centralBinom_succ_real (m : ℕ) :
    ((m + 1).centralBinom : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) / ((m : ℝ) + 1) := by
  apply (eq_div_iff (by positivity : (m : ℝ) + 1 ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ m

private theorem integral_sin_even (m : ℕ) :
    (∫ x in 0..Real.pi, Real.sin x ^ (2 * m)) =
      Real.pi * (m.centralBinom : ℝ) / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, integral_sin_pow, ih, centralBinom_succ_real, pow_succ (4 : ℝ) m]
    simp [Nat.cast_mul]
    field_simp
    ring

theorem integral_circleArgument_pow (m : ℕ) :
    (∫ x in 0..Real.pi, circleArgument x ^ m) = Real.pi * (m.centralBinom : ℝ) := by
  simp only [circleArgument, mul_pow, ← pow_mul, intervalIntegral.integral_const_mul,
    integral_sin_even]
  have h : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

private theorem integral_circle_weight (m : ℕ) :
    (∫ x in 0..Real.pi, (4 - circleArgument x) / 2 * circleArgument x ^ m) =
      Real.pi * (m.centralBinom : ℝ) / ((m : ℝ) + 1) := by
  have hfun (x : ℝ) :
      (4 - circleArgument x) / 2 * circleArgument x ^ m =
        2 * circleArgument x ^ m - (1 / 2) * circleArgument x ^ (m + 1) := by
    rw [pow_succ]
    ring
  simp_rw [hfun]
  have h₁ : Continuous (fun x => 2 * circleArgument x ^ m) := by
    unfold circleArgument
    fun_prop
  have h₂ : Continuous (fun x => (1 / 2) * circleArgument x ^ (m + 1)) := by
    unfold circleArgument
    fun_prop
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable 0 Real.pi)
    (h₂.intervalIntegrable 0 Real.pi)]
  simp only [intervalIntegral.integral_const_mul, integral_circleArgument_pow,
    centralBinom_succ_real]
  field_simp
  ring

noncomputable def outerTerm (n : ℕ) (x : ℝ) : ℝ :=
  ((4 - circleArgument x) / 2) * (weight (n : ℝ) * fiveCoefficient n) *
    (circleArgument x ^ 2 / 12 ^ (5 : ℕ)) ^ n

noncomputable def outerAverage : ℝ :=
  (∫ x in 0..Real.pi, ∑' n : ℕ, outerTerm n x) / Real.pi

theorem outerTerm_integral (n : ℕ) :
    (∫ x in 0..Real.pi, outerTerm n x) = Real.pi * term n := by
  let c : ℝ := weight (n : ℝ) * fiveCoefficient n / 12 ^ (5 * n)
  have hfun (x : ℝ) : outerTerm n x =
      c * ((4 - circleArgument x) / 2 * circleArgument x ^ (2 * n)) := by
    unfold outerTerm c
    rw [div_pow, ← pow_mul, ← pow_mul]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, integral_circle_weight, term_eq_centralBinom]
  unfold c
  push_cast
  ring

private theorem continuous_outerTerm (n : ℕ) : Continuous (outerTerm n) := by
  unfold outerTerm circleArgument
  fun_prop

private theorem norm_outerTerm_le (n : ℕ) (x : ℝ) :
    ‖outerTerm n x‖ ≤ 2 * (5646 * ((n : ℝ) + 1) ^ 3) * rate ^ n := by
  have hc₀ := circleArgument_nonneg x
  have hc := circleArgument_le x
  have hw := weight_nonneg (Nat.cast_nonneg (α := ℝ) n)
  have hf := fiveCoefficient_nonneg n
  have h₂ : (4 - circleArgument x) / 2 ≤ 2 := by linarith
  have h₀ : 0 ≤ (4 - circleArgument x) / 2 :=
    div_nonneg (sub_nonneg.mpr hc) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold outerTerm; positivity)]
  unfold outerTerm
  calc
    _ ≤ 2 * (5646 * ((n : ℝ) + 1) ^ 3 * 5 ^ (5 * n)) *
        ((4 : ℝ) ^ 2 / 12 ^ (5 : ℕ)) ^ n := by
      gcongr
      · exact weight_le (Nat.cast_nonneg n)
      · exact fiveCoefficient_le n
    _ = 2 * (5646 * ((n : ℝ) + 1) ^ 3) * rate ^ n := by
      rw [← rate_pow, div_pow, ← pow_mul, ← pow_mul]
      ring

theorem outerAverage_eq_tsum : outerAverage = ∑' n, term n := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  have hInt (n : ℕ) : Integrable (outerTerm n) μ :=
    ((continuous_outerTerm n).intervalIntegrable 0 Real.pi).1
  have hSum : Summable (fun n => ∫ x, ‖outerTerm n x‖ ∂μ) := by
    have hs := summable_cubic_mul_geometric rate_pos rate_lt_one (Real.pi * (2 * 5646))
    refine hs.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _)) ?_
    intro n
    change (∫ x in Set.Ioc (0 : ℝ) Real.pi, ‖outerTerm n x‖) ≤ _
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    calc
      _ ≤ ∫ _ in 0..Real.pi, 2 * (5646 * ((n : ℝ) + 1) ^ 3) * rate ^ n :=
        intervalIntegral.integral_mono_on Real.pi_pos.le
          ((continuous_outerTerm n).norm.intervalIntegrable 0 Real.pi) intervalIntegrable_const
          (fun x _ => norm_outerTerm_le n x)
      _ = _ := by rw [intervalIntegral.integral_const]; simp; ring
  have hInterchange := integral_tsum_of_summable_integral_norm hInt hSum
  unfold outerAverage
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  change (∫ x, ∑' n, outerTerm n x ∂μ) / Real.pi = _
  rw [← hInterchange]
  have hi (n : ℕ) : (∫ x, outerTerm n x ∂μ) = Real.pi * term n := by
    rw [← outerTerm_integral, intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [hi]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ Real.pi_ne_zero]

end Lean360
