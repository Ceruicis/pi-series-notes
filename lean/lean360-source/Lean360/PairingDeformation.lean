import Lean360.AngularDeterminant
import Lean360.BinomialExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory

namespace Lean360

private noncomputable abbrev angularPairing := angleFunctions outerRadius

theorem angle_nonzero (θ : Angles) (i : Fin 4) : anglePoint outerRadius θ i ≠ 0 := by
  intro h
  have hn := norm_anglePoint outerRadius θ i
  rw [h, norm_zero] at hn
  fin_cases i <;> norm_num [outerRadius] at hn

theorem angle_A_ne_zero (θ : Angles) :
    circleA (anglePoint outerRadius θ 0) ≠ 0 := by
  apply circleA_ne_zero_of_norm_gt_one
  rw [norm_anglePoint_outer]
  exact one_lt_outerRadius

private theorem angle_q_add_one_ne_zero (θ : Angles) : anglePoint outerRadius θ 0 + 1 ≠ 0 := by
  intro h
  have hn := norm_anglePoint_outer θ
  rw [eq_neg_of_add_eq_zero_left h] at hn
  norm_num [outerRadius] at hn

private theorem angle_T_ne_zero (θ : Angles) : (angleData outerRadius θ).T ≠ 0 := by
  change (pairingData (anglePoint outerRadius θ 0) (anglePoint outerRadius θ 1)
    (anglePoint outerRadius θ 2) (anglePoint outerRadius θ 3)).T ≠ 0
  rw [pairingT_eq_sub _ _ _ _ (angle_A_ne_zero θ) (angle_nonzero θ 1)]
  apply norm_pos_iff.mp
  have h₁ := norm_anglePoint_one outerRadius θ
  have h₂ := norm_anglePoint_two outerRadius θ
  have h₃ := norm_anglePoint_three outerRadius θ
  exact (by norm_num : (0 : ℝ) < 6).trans_le
    (norm_T_ge (norm_firstInner _ _ h₁ h₂) (norm_secondInner _ _ h₁ h₂) h₃)

private noncomputable def angleCorrection (θ : Angles) : ℂ :=
  let p := angleData outerRadius θ
  4 * p.B ^ 2 * p.U / (p.v * p.T ^ 2)

private theorem one_add_correction_ne_zero (θ : Angles) : 1 + angleCorrection θ ≠ 0 := by
  intro h
  have hu : angleCorrection θ = -1 := eq_neg_of_add_eq_zero_right h
  have hn : ‖angleCorrection θ‖ < 1 / 2 := norm_angleData_correction_lt_half θ
  norm_num [hu] at hn

theorem angle_Y_ne_zero (θ : Angles) : angularPairing.Y θ ≠ 0 := by
  change (angleData outerRadius θ).T * (1 + angleCorrection θ) ^ ((2 : ℂ)⁻¹) ≠ 0
  apply mul_ne_zero (angle_T_ne_zero θ)
  intro hh
  apply one_add_correction_ne_zero θ
  rw [← Complex.cpow_ofNat_inv_pow (1 + angleCorrection θ) 2, hh]
  norm_num

private theorem smooth_anglePoint (i : Fin 4) :
    ContDiff ℝ 2 (fun θ : Angles => anglePoint outerRadius θ i) := by
  have h₁ : ContDiff ℝ 2 (fun θ : Angles => (θ i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  have hExp : ContDiff ℝ 2 Complex.exp := Complex.contDiff_exp
  exact contDiff_const.mul (hExp.comp (contDiff_const.mul h₁))

private theorem smooth_angularPairing :
    ContDiff ℝ 2 (angularTuple angularPairing) ∧ ContDiff ℝ 2 angularPairing.Y := by
  rw [contDiff_iff_contDiffAt, contDiff_iff_contDiffAt]
  have hPoint (i : Fin 4) (θ : Angles) :
      ContDiffAt ℝ 2 (fun x => anglePoint outerRadius x i) θ := (smooth_anglePoint i).contDiffAt
  have hA (θ : Angles) :
      ContDiffAt ℝ 2 (fun x => circleA (anglePoint outerRadius x 0)) θ := by
    unfold circleA
    fun_prop (disch := exact angle_nonzero θ 0)
  have hB (θ : Angles) :
      ContDiffAt ℝ 2 (fun x => circleB (anglePoint outerRadius x 0)) θ := by
    unfold circleB
    fun_prop (disch := exact angle_nonzero θ 0)
  have hU (θ : Angles) : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).U) θ := by
    simp only [angleData, pairingData, div_eq_mul_inv]
    fun_prop (disch := exact mul_ne_zero (angle_nonzero θ 1) (pow_ne_zero _ (angle_nonzero θ 2)))
  have hU₀ (θ : Angles) : (angleData outerRadius θ).U ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (angle_A_ne_zero θ))
      (mul_ne_zero (angle_nonzero θ 1) (pow_ne_zero _ (angle_nonzero θ 2)))
  have hh (θ : Angles) : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).h) θ := by
    simp only [angleData, pairingData, div_eq_mul_inv]
    fun_prop (disch := exact angle_A_ne_zero θ)
  have hT (θ : Angles) : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).T) θ := by
    unfold PairingData.T
    have hv : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).v) θ := hPoint 3 θ
    have hAA : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).A) θ := hA θ
    fun_prop
  have hC (θ : Angles) : ContDiffAt ℝ 2 angleCorrection θ := by
    have hv : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).v) θ := hPoint 3 θ
    have hBB : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).B) θ := hB θ
    unfold angleCorrection
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact mul_ne_zero (angle_nonzero θ 3) (pow_ne_zero _ (angle_T_ne_zero θ)))
  constructor
  · intro θ
    apply (contDiffAt_pi).2
    intro i
    have ha := angle_A_ne_zero θ
    have hr := angle_nonzero θ 1
    have hu := angle_nonzero θ 2
    have hv := angle_nonzero θ 3
    have hu0 := hU₀ θ
    have hq₁ := angle_q_add_one_ne_zero θ
    have hAA : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).A) θ := hA θ
    have hBB : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).B) θ := hB θ
    have hV : ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).v) θ := hPoint 3 θ
    fin_cases i
    · change ContDiffAt ℝ 2 angularPairing.Q θ
      change ContDiffAt ℝ 2 (fun x =>
        (anglePoint outerRadius x 0 - 1) / (anglePoint outerRadius x 0 + 1) *
        ((anglePoint outerRadius x 1 + 1) * anglePoint outerRadius x 2 /
          (angleData outerRadius x).A) * (angleData outerRadius x).J) θ
      simp only [PairingData.J, div_eq_mul_inv]
      fun_prop (disch := assumption)
    · change ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).M) θ
      simp only [PairingData.M, PairingData.J, div_eq_mul_inv]
      fun_prop (disch := assumption)
    · change ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).N) θ
      simp only [PairingData.N, div_eq_mul_inv]
      fun_prop (disch := first | assumption |
        exact mul_ne_zero (mul_ne_zero ha hu0) hv)
    · change ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).F) θ
      unfold PairingData.F
      fun_prop
    · change ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).G) θ
      unfold PairingData.G
      fun_prop
  · intro θ
    let w : Angles → ℂ := fun x => 1 + angleCorrection x
    let a : Angles → ℝ := fun x => Real.sqrt ((‖w x‖ + (w x).re) / 2)
    have hwpos (x : Angles) : 0 < (w x).re := by
      have h := (Complex.abs_re_le_norm (angleCorrection x)).trans_lt
        (norm_angleData_correction_lt_half x)
      simpa only [w, Complex.add_re, Complex.one_re] using
        (by linarith [(neg_abs_le (angleCorrection x).re)] :
          0 < 1 + (angleCorrection x).re)
    have hapos (x : Angles) : 0 < a x :=
      Real.sqrt_pos.2 (by have := norm_nonneg (w x); have := hwpos x; dsimp [w] at *; linarith)
    have hw : ContDiffAt ℝ 2 w θ := contDiffAt_const.add (hC θ)
    have hwr : ContDiffAt ℝ 2 (fun x => (w x).re) θ := Complex.reCLM.contDiff.contDiffAt.comp θ hw
    have hwi : ContDiffAt ℝ 2 (fun x => (w x).im) θ := Complex.imCLM.contDiff.contDiffAt.comp θ hw
    have hwn : ContDiffAt ℝ 2 (fun x => ‖w x‖) θ := by
      simp only [Complex.norm_def, Complex.normSq_apply]
      apply ((hwr.mul hwr).add (hwi.mul hwi)).sqrt
      exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (hwpos θ) (hwpos θ)) (mul_self_nonneg _))
    have hda : ContDiffAt ℝ 2 a θ := by
      apply ((hwn.add hwr).div_const 2).sqrt
      exact ne_of_gt (div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) (hwpos θ)) (by norm_num))
    have hdai : ContDiffAt ℝ 2 (fun x => (w x).im / (2 * a x)) θ :=
      hwi.div (contDiffAt_const.mul hda) (by have := hapos θ; positivity)
    have hsqrt (x : Angles) : w x ^ ((2 : ℂ)⁻¹) =
        (a x : ℂ) + (((w x).im / (2 * a x) : ℝ) : ℂ) * Complex.I := by
      let s := w x ^ ((2 : ℂ)⁻¹)
      have hs : s.re = a x := Complex.cpow_inv_two_re _
      have hs2 : s ^ (2 : ℕ) = w x := Complex.cpow_ofNat_inv_pow _ 2
      have hi : (2 * a x) * s.im = (w x).im := by
        have h := congrArg Complex.im hs2
        rw [pow_two, Complex.mul_im, hs] at h
        linarith
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact hs
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_one, mul_zero, add_zero, zero_add]
        exact (eq_div_iff (by have := hapos x; positivity)).2 (by linarith [hi] :
          s.im * (2 * a x) = (w x).im)
    change ContDiffAt ℝ 2 (fun x => (angleData outerRadius x).T * w x ^ ((2 : ℂ)⁻¹)) θ
    simp_rw [hsqrt]
    apply (hT θ).mul
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hda).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp θ hdai).mul contDiffAt_const)

noncomputable def normalizedPairing : Angles → ComplexCoordinates 5 :=
  scaleTuple (fun θ => (angularPairing.Y θ)⁻¹) (angularTuple angularPairing)

theorem normalizedPairing_quadric (θ : Angles) : quadricEquation (normalizedPairing θ) = 1 := by
  let f := angularPairing
  have hy := angle_Y_ne_zero θ
  have h := point_square (anglePoint outerRadius θ 0) (anglePoint outerRadius θ 1)
    (anglePoint outerRadius θ 2) (anglePoint outerRadius θ 3) (angle_nonzero θ 0)
    (angle_q_add_one_ne_zero θ) (angle_nonzero θ 1) (angle_nonzero θ 2) (angle_A_ne_zero θ)
    (angle_nonzero θ 3) (angle_T_ne_zero θ)
  change (f.Y θ) ^ 2 = f.Q θ ^ 2 + f.F θ * f.M θ + f.G θ * f.N θ at h
  change ((f.Y θ)⁻¹ ^ (1 : ℕ) * f.Q θ) ^ 2 +
    ((f.Y θ)⁻¹ ^ (0 : ℕ) * f.F θ) * ((f.Y θ)⁻¹ ^ (2 : ℕ) * f.M θ) +
    ((f.Y θ)⁻¹ ^ (0 : ℕ) * f.G θ) * ((f.Y θ)⁻¹ ^ (2 : ℕ) * f.N θ) = 1
  simp only [pow_one, pow_zero, one_mul]
  field_simp [show f.Y θ ≠ 0 from hy]
  linear_combination -h

theorem continuous_pairingY : Continuous (angleFunctions outerRadius).Y :=
  smooth_angularPairing.2.continuous

theorem smooth_normalizedPairing : ContDiff ℝ 2 normalizedPairing := by
  have hY := smooth_angularPairing.2.inv angle_Y_ne_zero
  have hz := contDiff_pi.mp smooth_angularPairing.1
  exact contDiff_pi.mpr fun i => (hY.pow (powerWeights i)).mul (hz i)

private theorem anglePoint_period (i j : Fin 4) (θ : Angles) :
    anglePoint outerRadius (θ + (2 * Real.pi) • coordinateVector j) i =
      anglePoint outerRadius θ i := by
  by_cases h : i = j
  · subst i
    have he : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [mul_comm]
      exact Complex.exp_two_pi_mul_I
    simp [anglePoint, coordinateVector, Complex.ofReal_add, mul_add, Complex.exp_add, he]
  · simp [anglePoint, coordinateVector, Pi.single_eq_of_ne h]

theorem normalizedPairing_period (i : Fin 4) (θ : Angles) :
    normalizedPairing (θ + (2 * Real.pi) • coordinateVector i) = normalizedPairing θ := by
  unfold normalizedPairing scaleTuple angularTuple angularPairing angleFunctions angleData
  simp [anglePoint_period]

theorem pairingIntegrand_eq_normalized (θ : Angles) :
    angularDeterminant angularPairing θ / angularPairing.Y θ ^ 5 =
      quadricPullback normalizedPairing θ coordinateVector := by
  have hcD : ContDiff ℝ 2 (fun x => (angularPairing.Y x)⁻¹) :=
    smooth_angularPairing.2.inv angle_Y_ne_zero
  have hc := (hcD.differentiable (by decide)) θ
  have hz := (smooth_angularPairing.1.differentiable (by decide)) θ
  rw [quadricPullback_coordinate_eval, normalizedPairing, weightedJacobian_scaleTuple
    _ _ _ hc hz (inv_ne_zero (angle_Y_ne_zero θ)), angularDeterminant_eq_tuple _ _ hz]
  rw [inv_pow, div_eq_mul_inv, mul_comm]

theorem angularAverage_eq_deformation {t : ℝ} (ht : 0 ≤ t) :
    angularAverage angularPairing =
      (∫ θ in angularBox, quadricPullback (fun x => deformQuadric (normalizedPairing x) t)
        θ coordinateVector) / (2 * (Real.pi : ℂ)) ^ 4 := by
  unfold angularAverage
  rw [quadric_deformation_invariance normalizedPairing smooth_normalizedPairing
    normalizedPairing_quadric normalizedPairing_period ht]
  congr 1
  apply setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
  exact fun θ _ => pairingIntegrand_eq_normalized θ

theorem angle_Y_re_pos (θ : Angles) : 0 < ((angleFunctions outerRadius).Y θ).re := by
  let r := anglePoint outerRadius θ 1
  let u := anglePoint outerRadius θ 2
  let v := anglePoint outerRadius θ 3
  let a := firstInner r u
  let b := secondInner r u
  let T := (angleData outerRadius θ).T
  let w := 1 + angleCorrection θ
  let s := w ^ ((2 : ℂ)⁻¹)
  have hta : T = 12 - a - b - v := pairingT_eq_sub _ _ _ _ (angle_A_ne_zero θ) (angle_nonzero θ 1)
  have ha := norm_firstInner r u (norm_anglePoint_one outerRadius θ) (norm_anglePoint_two outerRadius θ)
  have hb := norm_secondInner r u (norm_anglePoint_one outerRadius θ) (norm_anglePoint_two outerRadius θ)
  have hv := norm_anglePoint_three outerRadius θ
  have hTr : 6 ≤ T.re := by
    have h₁ := Complex.abs_re_le_norm a
    have h₂ := Complex.abs_re_le_norm b
    have h₃ := Complex.abs_re_le_norm v
    rw [show ‖a‖ = 2 from ha] at h₁
    rw [show ‖b‖ = 2 from hb] at h₂
    rw [show ‖v‖ = 2 from hv] at h₃
    rw [hta]
    norm_num
    linarith [(le_abs_self a.re), (le_abs_self b.re), (le_abs_self v.re)]
  have hTi : |T.im| ≤ 6 := by
    have h₁ := Complex.abs_im_le_norm a
    have h₂ := Complex.abs_im_le_norm b
    have h₃ := Complex.abs_im_le_norm v
    rw [show ‖a‖ = 2 from ha] at h₁
    rw [show ‖b‖ = 2 from hb] at h₂
    rw [show ‖v‖ = 2 from hv] at h₃
    rw [abs_le] at h₁ h₂ h₃ ⊢
    rw [hta]
    norm_num
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have hw : 0 < w.re := by
    have h := (Complex.abs_re_le_norm (angleCorrection θ)).trans_lt (norm_angleData_correction_lt_half θ)
    change 0 < (1 + angleCorrection θ).re
    simp only [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le (angleCorrection θ).re]
  have hs : 0 < s.re := by
    change 0 < (w ^ ((2 : ℂ)⁻¹)).re
    rw [Complex.cpow_inv_two_re]
    exact Real.sqrt_pos.2 (by linarith [norm_nonneg w])
  have hs' : |s.im| < s.re := by
    have h := congrArg Complex.re (show s ^ (2 : ℕ) = w from Complex.cpow_ofNat_inv_pow _ 2)
    rw [pow_two, Complex.mul_re] at h
    have hsq : |s.im| ^ 2 < s.re ^ 2 := by nlinarith [sq_abs s.im]
    exact (sq_lt_sq₀ (abs_nonneg _) hs.le).mp hsq
  have hbnd : T.im * s.im < T.re * s.re := calc
    _ ≤ |T.im| * |s.im| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ 6 * |s.im| := mul_le_mul_of_nonneg_right hTi (abs_nonneg _)
    _ < 6 * s.re := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hTr hs.le
  change 0 < (T * s).re
  rw [Complex.mul_re]
  linarith

end Lean360
