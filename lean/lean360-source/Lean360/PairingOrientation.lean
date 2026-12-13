import Lean360.IntersectionContributions
import Mathlib.Analysis.Complex.RealDeriv

open Set
open scoped Topology

namespace Lean360

attribute [local instance] continuousSMulRealComplex

private noncomputable abbrev q (x : Angles) := anglePoint outerRadius x 0
private noncomputable abbrev r (x : Angles) := anglePoint outerRadius x 1
private noncomputable abbrev u (x : Angles) := anglePoint outerRadius x 2
private noncomputable abbrev v (x : Angles) := anglePoint outerRadius x 3

private noncomputable def lengthR (x : Angles) := Real.sqrt (2 - 2 * Real.cos (x 1))
private noncomputable def lengthQ (x : Angles) := ellipseHalfWidth + Real.cos (x 0)
private noncomputable def reciprocalParameter (r : ℂ) := (r - 1) ^ 2 / r

private noncomputable def phaseP (x : Angles) := (r x - 1) * u x / circleA (q x)
private noncomputable def phaseW (x : Angles) :=
  -(v x * (circleB (q x) + reciprocalParameter (r x))) /
    (circleA (q x) * reciprocalParameter (r x) ^ 2)

private theorem re_anglePoint (x : Angles) (i : Fin 4) :
    (anglePoint outerRadius x i).re = (![outerRadius, 1, 2, 2] i : ℝ) * Real.cos (x i) := by
  rw [anglePoint, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos]

private theorem im_anglePoint (x : Angles) (i : Fin 4) :
    (anglePoint outerRadius x i).im = (![outerRadius, 1, 2, 2] i : ℝ) * Real.sin (x i) := by
  rw [anglePoint, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sin]

private theorem lengthR_eq (x : Angles) : lengthR x = ‖r x - 1‖ := by
  unfold lengthR
  rw [← show (r x).re = Real.cos (x 1) by simpa using re_anglePoint x 1,
    ← norm_unit_sub_one_sq (norm_anglePoint_one outerRadius x), Real.sqrt_sq (norm_nonneg _)]

private theorem lengthQ_eq (x : Angles) : ‖circleA (q x)‖ = 2 * lengthQ x := by
  rw [norm_circleA_at_radius (norm_anglePoint_outer x)]
  rw [show (q x).re = outerRadius * Real.cos (x 0) from re_anglePoint x 0]
  unfold lengthQ
  have h : outerRadius ≠ 0 := by norm_num [outerRadius]
  rw [mul_comm outerRadius, mul_div_cancel_right₀ _ h]

private noncomputable def normDifference (a l : ℝ) :=
  (4 - l ^ 2) ^ 2 + (2 * a) ^ 2 -
    2 * (4 - l ^ 2) * (2 * ellipseHalfWidth * a + 2 - 2 * ellipseHalfWidth ^ 2)

private theorem normDifference_diag (l : ℝ) :
    normDifference l l - l ^ 10 = -intersectionPolynomial l := by
  rw [intersectionPolynomial_explicit]
  unfold normDifference
  ring

private theorem normDifference_eq (x : Angles) :
    Complex.normSq (circleB (q x) + reciprocalParameter (r x)) =
      normDifference (lengthQ x) (lengthR x) := by
  have hB : circleB (q x) = 4 - circleA (q x) :=
    eq_sub_of_add_eq' (circleA_add_circleB (q x))
  rw [reciprocalParameter, unit_sub_one_sq_div (norm_anglePoint_one outerRadius x),
    ← lengthR_eq, hB, show (4 : ℂ) - circleA (q x) + -((lengthR x ^ 2 : ℝ) : ℂ) =
      ((4 - lengthR x ^ 2 : ℝ) : ℂ) - circleA (q x) by push_cast; ring,
    Complex.normSq_eq_norm_sq, normSq_sub_circleA, lengthQ_eq,
    re_circleA_at_radius (norm_anglePoint_outer x) (lengthQ_eq x)]
  rfl

private theorem normSq_phaseP (x : Angles) :
    Complex.normSq (phaseP x) = lengthR x ^ 2 / lengthQ x ^ 2 := by
  have hq : lengthQ x ≠ 0 := by
    intro h
    have he := lengthQ_eq x
    rw [h, mul_zero, norm_eq_zero] at he
    exact angle_A_ne_zero x he
  rw [phaseP, Complex.normSq_eq_norm_sq, norm_div, norm_mul, ← lengthR_eq,
    norm_anglePoint_two, lengthQ_eq]
  field_simp

private theorem normSq_phaseW (x : Angles) :
    Complex.normSq (phaseW x) = normDifference (lengthQ x) (lengthR x) /
      (lengthQ x ^ 2 * lengthR x ^ 8) := by
  rw [phaseW, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul,
    normDifference_eq, map_pow Complex.normSq, Complex.normSq_eq_norm_sq (v x), norm_anglePoint_three,
    Complex.normSq_eq_norm_sq (circleA (q x)), lengthQ_eq,
    reciprocalParameter, unit_sub_one_sq_div (norm_anglePoint_one outerRadius x), ← lengthR_eq,
    Complex.normSq_neg, Complex.normSq_ofReal]
  have hden : (2 * lengthQ x) ^ 2 * (lengthR x ^ 2 * lengthR x ^ 2) ^ 2 =
      4 * (lengthQ x ^ 2 * lengthR x ^ 8) := by ring
  rw [hden, show (2 : ℝ) ^ 2 * normDifference (lengthQ x) (lengthR x) =
    4 * normDifference (lengthQ x) (lengthR x) by ring]
  exact mul_div_mul_left _ _ (by norm_num)

private theorem phase_values (x : Angles)
    (hF : (angleFunctions outerRadius).F x = 0) (hG : (angleFunctions outerRadius).G x = 0) :
    lengthQ x = lengthR x ∧ 1 < lengthR x ∧ lengthR x < 101 / 100 ∧
      intersectionPolynomial (lengthR x) = 0 ∧ phaseP x = 1 ∧ phaseW x = 1 := by
  obtain ⟨hl, hPol, hA, hu, hv⟩ := pairing_zero_coordinates
    (norm_anglePoint_outer x) (norm_anglePoint_one outerRadius x)
    (norm_anglePoint_two outerRadius x) (norm_anglePoint_three outerRadius x) hF hG
  rw [← lengthR_eq] at hl hPol hA hv
  have hlq : lengthQ x = lengthR x := by linarith [lengthQ_eq x]
  have hA₀ : circleA (q x) ≠ 0 := angle_A_ne_zero x
  have hℓ₀ : lengthR x ≠ 0 := (zero_lt_one.trans hl.1).ne'
  have hB₀ : circleB (q x) - ((lengthR x ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hn := norm_anglePoint_three outerRadius x
    rw [hv, h, div_zero, norm_zero] at hn
    norm_num at hn
  refine ⟨hlq, hl.1, hl.2, hPol, ?_, ?_⟩
  · exact sub_eq_zero.mp hF
  · change v x = _ at hv
    rw [phaseW, reciprocalParameter, unit_sub_one_sq_div (norm_anglePoint_one outerRadius x),
      ← lengthR_eq, neg_pow_two, ← Complex.ofReal_pow, ← pow_mul, ← sub_eq_add_neg, hv]
    have hh : (circleA (q x) * ((lengthR x ^ 4 : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero hA₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hℓ₀))
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hℓ₀))

theorem differentiableAt_angle (x : Angles) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => anglePoint outerRadius y i) x := by
  have h₁ : DifferentiableAt ℝ (fun y : Angles => (y i : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hasFDerivAt_apply i x).differentiableAt
  exact (Complex.differentiableAt_exp.comp x (h₁.const_mul Complex.I)).const_mul _

theorem fderiv_angle_apply (x w : Angles) (i : Fin 4) :
    fderiv ℝ (fun y => anglePoint outerRadius y i) x w =
      (w i : ℂ) * Complex.I * anglePoint outerRadius x i := by
  let R := (![outerRadius, 1, 2, 2] i : ℝ)
  have hd : HasDerivAt (fun s : ℝ => (R : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * (x i : ℂ)))) (x i) := by
    have h := (((hasDerivAt_id' (x i : ℂ)).const_mul Complex.I).cexp.const_mul (R : ℂ)).comp_ofReal
    convert h using 1
    ring
  let p : Angles →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := (hd.hasFDerivAt.comp x p.hasFDerivAt).fderiv
  have he := congrArg (fun L : Angles →L[ℝ] ℂ => L w) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] at he
  change _ = (w i : ℂ) * (_ : ℂ) at he
  exact he.trans (by unfold anglePoint; ring)

private theorem lengthQ_deriv (x w : Angles) :
    fderiv ℝ lengthQ x w = -Real.sin (x 0) * w 0 := by
  have h := ((hasFDerivAt_apply 0 x).cos.const_add ellipseHalfWidth).fderiv
  exact congrArg (fun L : Angles →L[ℝ] ℝ => L w) h

private theorem lengthR_deriv (x w : Angles) (hx : 0 < lengthR x) :
    fderiv ℝ lengthR x w = Real.sin (x 1) / lengthR x * w 1 := by
  have h₀ : (2 - 2 * Real.cos (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mp hx)
  have h := (((hasFDerivAt_const (2 : ℝ) x).sub
    ((hasFDerivAt_apply 1 x).cos.const_mul 2)).sqrt h₀).fderiv
  have hk := congrArg (fun L : Angles →L[ℝ] ℝ => L w) h
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hk
  change fderiv ℝ lengthR x w = _ at hk
  rw [hk]
  change (1 / (2 * lengthR x)) * (0 - 2 * (-Real.sin (x 1) * w 1)) = _
  field_simp [hx.ne']
  ring

private theorem differentiableAt_lengths (x : Angles) (hx : 0 < lengthR x) :
    DifferentiableAt ℝ lengthQ x ∧ DifferentiableAt ℝ lengthR x := by
  refine ⟨((hasFDerivAt_apply 0 x).cos.const_add ellipseHalfWidth).differentiableAt, ?_⟩
  exact (((hasFDerivAt_const (2 : ℝ) x).sub ((hasFDerivAt_apply 1 x).cos.const_mul 2)).sqrt
    (Real.sqrt_pos.mp hx).ne').differentiableAt

private theorem fderiv_normSq_one (f : Angles → ℂ) {x w : Angles}
    (hf : DifferentiableAt ℝ f x) (h₁ : f x = 1) :
    fderiv ℝ (fun y => Complex.normSq (f y) - 1) x w =
      2 * (fderiv ℝ f x w).re := by
  have hr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hd := ((hr.mul hr).add (hi.mul hi)).sub_const 1
  have he := congrArg (fun L : Angles →L[ℝ] ℝ => L w) hd.fderiv
  simpa only [Complex.normSq_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, Complex.reCLM_apply,
    Function.comp_apply, Pi.mul_apply, Pi.add_apply,
    Complex.imCLM_apply, h₁, Complex.one_re, Complex.one_im, one_smul, zero_smul,
    add_zero, two_mul] using he

private theorem fderiv_div_zero_numerator {a b : Angles → ℝ} {x w : Angles}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h₀ : a x = 0) (hb₀ : b x ≠ 0) :
    fderiv ℝ (fun y => a y / b y) x w = (fderiv ℝ a x w) / b x := by
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) hb₀).comp x hb.hasFDerivAt
  have hd := (ha.hasFDerivAt.mul hi).fderiv
  have he := congrArg (fun L : Angles →L[ℝ] ℝ => L w) hd
  simp only [ContinuousLinearMap.smul_apply, h₀, zero_smul,
    zero_add, smul_eq_mul] at he
  change fderiv ℝ (fun y => a y * (b y)⁻¹) x w = (b x)⁻¹ * fderiv ℝ a x w at he
  rw [div_eq_mul_inv, mul_comm (fderiv ℝ a x w)]
  exact he

private theorem fderiv_phaseP_real (x w : Angles)
    (hp : phaseP x = 1) (hd : DifferentiableAt ℝ phaseP x)
    (hl : lengthQ x = lengthR x) (hlp : 0 < lengthR x) :
    (fderiv ℝ phaseP x w).re =
      (fderiv ℝ lengthR x w - fderiv ℝ lengthQ x w) / lengthR x := by
  have ⟨hQ, hR⟩ := differentiableAt_lengths x hlp
  let a (y : Angles) := (lengthR y - lengthQ y) * (lengthR y + lengthQ y)
  let b (y : Angles) := lengthQ y ^ 2
  have ha : DifferentiableAt ℝ a x := (hR.sub hQ).mul (hR.add hQ)
  have hb : DifferentiableAt ℝ b x := hQ.pow 2
  have hb₀ : lengthQ x ≠ 0 := by rw [hl]; exact hlp.ne'
  have hh (y : Angles) : Complex.normSq (phaseP y) - 1 = a y / b y := by
    rw [normSq_phaseP]
    have hnn : lengthQ y ≠ 0 := by
      intro he
      have hh := lengthQ_eq y
      rw [he, mul_zero, norm_eq_zero] at hh
      exact angle_A_ne_zero y hh
    dsimp [a, b]
    field_simp
    ring
  have hg := fderiv_normSq_one phaseP (w := w) hd hp
  simp_rw [hh] at hg
  rw [fderiv_div_zero_numerator ha hb (by simp [a, hl]) (pow_ne_zero _ hb₀)] at hg
  have hh' := congrArg (fun L : Angles →L[ℝ] ℝ => L w)
    ((hR.hasFDerivAt.sub hQ.hasFDerivAt).mul (hR.hasFDerivAt.add hQ.hasFDerivAt)).fderiv
  simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.smul_apply, hl, sub_self, zero_smul, zero_add, smul_eq_mul] at hh'
  change fderiv ℝ a x w = _ at hh'
  change fderiv ℝ a x w / lengthQ x ^ 2 = _ at hg
  rw [hh', hl] at hg
  rw [show (lengthR x + lengthR x) * (fderiv ℝ lengthR x w - fderiv ℝ lengthQ x w) /
      lengthR x ^ 2 = 2 * ((fderiv ℝ lengthR x w - fderiv ℝ lengthQ x w) / lengthR x) by
    field_simp [hlp.ne']
    ring] at hg
  linarith only [hg]

private noncomputable def normCorrection (a l : ℝ) :=
  (a + l) * (4 - l ^ 8) - 4 * (4 - l ^ 2) * ellipseHalfWidth

private theorem normDifference_split (a l : ℝ) :
    normDifference a l - a ^ 2 * l ^ 8 = -intersectionPolynomial l +
      (a - l) * normCorrection a l := by
  rw [← normDifference_diag]
  unfold normDifference normCorrection
  ring

private theorem fderiv_phaseW_real (x w : Angles)
    (hp : phaseW x = 1) (hd : DifferentiableAt ℝ phaseW x)
    (hl : lengthQ x = lengthR x) (hlp : 0 < lengthR x) (hz : intersectionPolynomial (lengthR x) = 0) :
    (fderiv ℝ phaseW x w).re =
      -(normCorrection (lengthQ x) (lengthR x) / (2 * lengthR x ^ 9)) *
        ((fderiv ℝ lengthR x w - fderiv ℝ lengthQ x w) / lengthR x) -
      (deriv intersectionPolynomial (lengthR x) / (2 * lengthR x ^ 10)) *
        fderiv ℝ lengthR x w := by
  have ⟨hQ, hR⟩ := differentiableAt_lengths x hlp
  let a (y : Angles) := -(intersectionPolynomial (lengthR y)) +
    (lengthQ y - lengthR y) * normCorrection (lengthQ y) (lengthR y)
  let b (y : Angles) := lengthQ y ^ 2 * lengthR y ^ 8
  have hS : DifferentiableAt ℝ (fun y => normCorrection (lengthQ y) (lengthR y)) x := by
    unfold normCorrection
    fun_prop
  have hF := (intersectionPolynomial_hasDerivAt (lengthR x)).hasFDerivAt.comp x hR.hasFDerivAt
  have hD := hQ.hasFDerivAt.sub hR.hasFDerivAt
  have hN := hF.neg.add (hD.mul hS.hasFDerivAt)
  have hb : DifferentiableAt ℝ b x := (hQ.pow 2).mul (hR.pow 8)
  have hb₀ : b x ≠ 0 := by unfold b; rw [hl]; positivity
  have hEvent : (fun y => Complex.normSq (phaseW y) - 1) =ᶠ[𝓝 x] (fun y => a y / b y) := by
    filter_upwards [hb.continuousAt.eventually_ne hb₀] with y hy
    change b y ≠ 0 at hy
    rw [normSq_phaseW]
    change normDifference (lengthQ y) (lengthR y) / b y - 1 = _
    rw [← div_self hy, ← sub_div]
    change (normDifference (lengthQ y) (lengthR y) - b y) / b y = _
    have h := normDifference_split (lengthQ y) (lengthR y)
    exact congrArg (fun k : ℝ => k / b y) h
  have ha : DifferentiableAt ℝ a x := hN.differentiableAt
  have h₂ := fderiv_div_zero_numerator ha hb (w := w)
    (by simp [a, hl, hz]) hb₀
  have he := congrArg (fun L : Angles →L[ℝ] ℝ => L w) hN.fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.sub_apply, Pi.sub_apply,
    smul_eq_mul, hl, sub_self, zero_mul, zero_add] at he
  change fderiv ℝ a x w = _ at he
  have hg := fderiv_normSq_one phaseW (w := w) hd hp
  rw [hEvent.fderiv_eq, h₂, he] at hg
  change _ / (lengthQ x ^ 2 * lengthR x ^ 8) = _ at hg
  rw [hl] at hg
  rw [← pow_add] at hg
  rw [show 2 + 8 = (10 : ℕ) by decide] at hg
  have hReq :
      (fderiv ℝ phaseW x w).re =
        (-(deriv intersectionPolynomial (lengthR x) * fderiv ℝ lengthR x w) +
          normCorrection (lengthQ x) (lengthR x) * (fderiv ℝ lengthQ x w - fderiv ℝ lengthR x w)) /
          (2 * lengthR x ^ 10) := by
    rw [mul_comm (2 : ℝ), ← div_div]
    rw [hl, mul_comm (deriv intersectionPolynomial (lengthR x)) (fderiv ℝ lengthR x w)]
    linarith only [hg]
  rw [hReq]
  field_simp [hlp.ne']
  ring

private noncomputable def outerPair (x : Angles) : ℂ × ℂ := (q x, r x)

private noncomputable def phasePCoefficient (z : ℂ × ℂ) :=
  (z.2 - 1) / circleA z.1

private noncomputable def phaseWCoefficient (z : ℂ × ℂ) :=
  -(circleB z.1 + reciprocalParameter z.2) / (circleA z.1 * reciprocalParameter z.2 ^ 2)

private theorem phaseP_factor (x : Angles) :
    phaseP x = phasePCoefficient (outerPair x) * u x := by
  unfold phaseP phasePCoefficient outerPair
  ring

private theorem phaseW_factor (x : Angles) :
    phaseW x = phaseWCoefficient (outerPair x) * v x := by
  unfold phaseW phaseWCoefficient outerPair
  ring

private theorem reciprocalParameter_ne_zero (x : Angles) (h : 0 < lengthR x) :
    reciprocalParameter (r x) ≠ 0 := by
  rw [reciprocalParameter, unit_sub_one_sq_div (norm_anglePoint_one outerRadius x), ← lengthR_eq]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ h.ne'))

private theorem differentiableAt_phaseCoefficients (x : Angles) (h : 0 < lengthR x) :
    DifferentiableAt ℝ phasePCoefficient (outerPair x) ∧
      DifferentiableAt ℝ phaseWCoefficient (outerPair x) := by
  have ha := angle_A_ne_zero x
  have hr := reciprocalParameter_ne_zero x h
  have hq₀ : (outerPair x).1 ≠ 0 := angle_nonzero x 0
  have hr₀ : (outerPair x).2 ≠ 0 := angle_nonzero x 1
  have hA : DifferentiableAt ℝ (fun z : ℂ × ℂ => circleA z.1) (outerPair x) := by
    unfold circleA
    fun_prop (disch := assumption)
  have hB : DifferentiableAt ℝ (fun z : ℂ × ℂ => circleB z.1) (outerPair x) := by
    unfold circleB
    fun_prop (disch := assumption)
  have hR : DifferentiableAt ℝ (fun z : ℂ × ℂ => reciprocalParameter z.2) (outerPair x) := by
    unfold reciprocalParameter
    simp only [div_eq_mul_inv]
    fun_prop (disch := assumption)
  constructor
  · unfold phasePCoefficient
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact ha)
  · unfold phaseWCoefficient
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact mul_ne_zero ha (pow_ne_zero _ hr))

private theorem differentiableAt_outerPair (x : Angles) :
    DifferentiableAt ℝ outerPair x :=
  (differentiableAt_angle x 0).prodMk (differentiableAt_angle x 1)

private theorem fderiv_outerPair_phase_direction (x : Angles) (i : Fin 4)
    (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    fderiv ℝ outerPair x (coordinateVector i) = 0 := by
  have h := congrArg (fun L : Angles →L[ℝ] ℂ × ℂ => L (coordinateVector i))
    ((differentiableAt_angle x 0).hasFDerivAt.prodMk (differentiableAt_angle x 1).hasFDerivAt).fderiv
  change _ = (fderiv ℝ q x (coordinateVector i), fderiv ℝ r x (coordinateVector i)) at h
  exact h.trans (by
    rw [fderiv_angle_apply, fderiv_angle_apply]
    simp [coordinateVector, Pi.single_eq_of_ne h₀.symm, Pi.single_eq_of_ne h₁.symm])

private theorem differentiableAt_phaseFactor (x : Angles) (c : ℂ × ℂ → ℂ) (j : Fin 4)
    (hc : DifferentiableAt ℝ c (outerPair x)) :
    DifferentiableAt ℝ (fun y => c (outerPair y) * anglePoint outerRadius y j) x :=
  (hc.comp x (differentiableAt_outerPair x)).mul (differentiableAt_angle x j)

private theorem fderiv_phaseFactor_im (x : Angles) (c : ℂ × ℂ → ℂ) (j i : Fin 4)
    (hc : DifferentiableAt ℝ c (outerPair x))
    (he : c (outerPair x) * anglePoint outerRadius x j = 1) (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    (fderiv ℝ (fun y => c (outerPair y) * anglePoint outerRadius y j) x (coordinateVector i)).im =
      if j = i then 1 else 0 := by
  have hC := hc.hasFDerivAt.comp x (differentiableAt_outerPair x).hasFDerivAt
  have hz := congrArg (fun L : Angles →L[ℝ] ℂ => L (coordinateVector i))
    (hC.mul (differentiableAt_angle x j).hasFDerivAt).fderiv
  have hV := fderiv_outerPair_phase_direction x i h₀ h₁
  change fderiv ℝ (fun y => c (outerPair y) * anglePoint outerRadius y j) x (coordinateVector i) =
    c (outerPair x) * fderiv ℝ (fun y => anglePoint outerRadius y j) x (coordinateVector i) +
      anglePoint outerRadius x j * fderiv ℝ c (outerPair x)
        (fderiv ℝ outerPair x (coordinateVector i)) at hz
  rw [hV, map_zero, mul_zero, add_zero] at hz
  rw [hz, fderiv_angle_apply]
  by_cases h : j = i
  · subst j
    have hh : c (outerPair x) * ((↑(coordinateVector i i) : ℂ) * Complex.I *
        anglePoint outerRadius x i) = Complex.I := by
      simp [coordinateVector]
      calc
        _ = Complex.I * (c (outerPair x) * anglePoint outerRadius x i) := by ring
        _ = _ := by rw [he, mul_one]
    rw [hh, Complex.I_im, if_pos rfl]
  · rw [if_neg h]
    simp [coordinateVector, Pi.single_eq_of_ne h]

private noncomputable def residualMatrix (f g : Angles → ℂ) (x : Angles) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => realParts
    (fun _ => fderiv ℝ f x (coordinateVector j)) (fun _ => fderiv ℝ g x (coordinateVector j)) x i

private theorem residualMatrix_det (f g : Angles → ℂ) (x : Angles)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    (residualMatrix f g x).det = (fderiv ℝ (realParts f g) x).det := by
  let F : AngularFunctions := ⟨f, f, f, f, g, g⟩
  rw [← realJacobian_eq_fderiv_det F x hf hg]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  have h₁ := congrArg (fun L : Angles →L[ℝ] ℝ => L (coordinateVector j))
    (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have h₂ := congrArg (fun L : Angles →L[ℝ] ℝ => L (coordinateVector j))
    (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have h₃ := congrArg (fun L : Angles →L[ℝ] ℝ => L (coordinateVector j))
    (Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  have h₄ := congrArg (fun L : Angles →L[ℝ] ℝ => L (coordinateVector j))
    (Complex.imCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  fin_cases i
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm
  · exact h₄.symm

private theorem residualMatrix_phase_det (x : Angles)
    (hF : (angleFunctions outerRadius).F x = 0) (hG : (angleFunctions outerRadius).G x = 0) :
    (residualMatrix phaseP phaseW x).det =
      (Real.sin (x 0) / lengthR x) *
        (deriv intersectionPolynomial (lengthR x) / (2 * lengthR x ^ 10) *
          (Real.sin (x 1) / lengthR x)) := by
  obtain ⟨hEq, h₁, _, hPol, hP, hW⟩ := phase_values x hF hG
  have hL := zero_lt_one.trans h₁
  obtain ⟨hPC, hWC⟩ := differentiableAt_phaseCoefficients x hL
  have hP_d : DifferentiableAt ℝ phaseP x := by
    rw [funext phaseP_factor]
    exact differentiableAt_phaseFactor x _ 2 hPC
  have hW_d : DifferentiableAt ℝ phaseW x := by
    rw [funext phaseW_factor]
    exact differentiableAt_phaseFactor x _ 3 hWC
  let A := Real.sin (x 0) / lengthR x
  let B := (Real.sin (x 1) / lengthR x) / lengthR x
  let C := -(normCorrection (lengthQ x) (lengthR x) / (2 * lengthR x ^ 9))
  let D := -(deriv intersectionPolynomial (lengthR x) / (2 * lengthR x ^ 10) *
    (Real.sin (x 1) / lengthR x))
  let ImP (j : Fin 4) := (fderiv ℝ phaseP x (coordinateVector j)).im
  let ImW (j : Fin 4) := (fderiv ℝ phaseW x (coordinateVector j)).im
  have hPR (j : Fin 4) :
      (fderiv ℝ phaseP x (coordinateVector j)).re = (![A,B,0,0] : Fin 4 → ℝ) j := by
    rw [fderiv_phaseP_real x _ hP hP_d hEq hL, lengthQ_deriv, lengthR_deriv _ _ hL]
    fin_cases j <;> simp [A, B, coordinateVector]
  have hWR (j : Fin 4) :
      (fderiv ℝ phaseW x (coordinateVector j)).re = (![C*A,C*B+D,0,0] : Fin 4 → ℝ) j := by
    rw [fderiv_phaseW_real x _ hW hW_d hEq hL hPol, lengthQ_deriv, lengthR_deriv _ _ hL]
    fin_cases j <;> simp [A, B, C, D, coordinateVector, sub_eq_add_neg]
  have hPI (j : Fin 4) (h₀ : j ≠ 0) (h₁ : j ≠ 1) : ImP j = if j = 2 then 1 else 0 := by
    have h := fderiv_phaseFactor_im x _ 2 j hPC ((phaseP_factor x).symm.trans hP) h₀ h₁
    simpa only [ImP, funext phaseP_factor, eq_comm] using h
  have hWI (j : Fin 4) (h₀ : j ≠ 0) (h₁ : j ≠ 1) : ImW j = if j = 3 then 1 else 0 := by
    have h := fderiv_phaseFactor_im x _ 3 j hWC ((phaseW_factor x).symm.trans hW) h₀ h₁
    simpa only [ImW, funext phaseW_factor, eq_comm] using h
  let M : Matrix (Fin 4) (Fin 4) ℝ := ![![A,B,0,0], ![ImP 0, ImP 1, 1, 0],
    ![C*A,C*B+D,0,0], ![ImW 0, ImW 1, 0, 1]]
  have hM : residualMatrix phaseP phaseW x = M := by
    apply Matrix.ext
    intro i j
    fin_cases i
    · exact hPR j
    · fin_cases j
      · rfl
      · rfl
      · exact hPI 2 (by decide) (by decide)
      · exact hPI 3 (by decide) (by decide)
    · exact hWR j
    · fin_cases j
      · rfl
      · rfl
      · exact hWI 2 (by decide) (by decide)
      · exact hWI 3 (by decide) (by decide)
  rw [hM, Matrix.det_succ_row_zero]
  simp [M, Matrix.det_fin_three, Fin.sum_univ_succ, A, D,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 by decide,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 by decide]
  ring

private theorem residualMatrix_transform_det (f g p w : Angles → ℂ) (x : Angles) (c d : ℂ)
    (h₁ : ∀ a, fderiv ℝ f x a = fderiv ℝ p x a)
    (h₂ : ∀ a, fderiv ℝ g x a = c * fderiv ℝ p x a + d * fderiv ℝ w x a) :
    (residualMatrix f g x).det = Complex.normSq d * (residualMatrix p w x).det := by
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1,0,0,0], ![0,1,0,0], ![c.re,-c.im,d.re,-d.im], ![c.im,c.re,d.im,d.re]]
  have he : residualMatrix f g x = T * residualMatrix p w x := by
    apply Matrix.ext
    intro i j
    fin_cases i <;>
      simp [residualMatrix, T, realParts, Matrix.mul_apply, Fin.sum_univ_succ, h₁, h₂,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
  have ht : T.det = Complex.normSq d := by
    rw [Matrix.det_succ_row_zero]
    simp [T, Complex.normSq_apply, Matrix.det_fin_three, Fin.sum_univ_succ]
  rw [he, Matrix.det_mul, ht]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem pairing_realJacobian_orientation (x : Angles)
    (hF : (angleFunctions outerRadius).F x = 0)
    (hG : (angleFunctions outerRadius).G x = 0) :
    0 < realJacobian (angleFunctions outerRadius) x * intersectionOrientation x := by
  let f := angleFunctions outerRadius
  let A (y : Angles) := circleA (q y)
  let B (y : Angles) := circleB (q y)
  let L (y : Angles) := reciprocalParameter (r y)
  let U (y : Angles) := (angleData outerRadius y).U
  let c (y : Angles) := -(U y * (phaseP y + 1) * (A y * (U y + L y) + v y))
  let d (y : Angles) := -(A y * L y ^ 2)
  obtain ⟨hEq, h₁, h₂, hPol, hP, hW⟩ := phase_values x hF hG
  have hL := zero_lt_one.trans h₁
  have hRange : lengthR x ∈ Icc 1 2 := ⟨h₁.le, h₂.le.trans (by norm_num)⟩
  have hL₀ : L x ≠ 0 := reciprocalParameter_ne_zero x hL
  have hd₀ : A x * L x ^ 2 ≠ 0 := mul_ne_zero (angle_A_ne_zero x) (pow_ne_zero _ hL₀)
  obtain ⟨hPC, hWC⟩ := differentiableAt_phaseCoefficients x hL
  have hPd : DifferentiableAt ℝ phaseP x := by
    rw [funext phaseP_factor]
    exact differentiableAt_phaseFactor x _ 2 hPC
  have hWd : DifferentiableAt ℝ phaseW x := by
    rw [funext phaseW_factor]
    exact differentiableAt_phaseFactor x _ 3 hWC
  have hq := differentiableAt_angle x 0
  have hr := differentiableAt_angle x 1
  have hu := differentiableAt_angle x 2
  have hv := differentiableAt_angle x 3
  have hAd : DifferentiableAt ℝ A x := by
    unfold A circleA
    fun_prop (disch := exact angle_nonzero x 0)
  have hLd : DifferentiableAt ℝ L x := by
    unfold L reciprocalParameter
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact angle_nonzero x 1)
  have hUd : DifferentiableAt ℝ U x := by
    change DifferentiableAt ℝ (fun y => A y ^ 2 / (r y * u y ^ 2)) x
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact mul_ne_zero (angle_nonzero x 1) (pow_ne_zero _ (angle_nonzero x 2)))
  have hCd : DifferentiableAt ℝ c x := by unfold c; fun_prop
  have hDd : DifferentiableAt ℝ d x := by unfold d; fun_prop
  have hUL (y : Angles) : U y * phaseP y ^ 2 = L y := by
    change A y ^ 2 / (r y * u y ^ 2) * ((r y - 1) * u y / A y) ^ 2 = (r y - 1) ^ 2 / r y
    field_simp [show A y ≠ 0 from angle_A_ne_zero y, angle_nonzero y 1, angle_nonzero y 2]
  have hFG (y : Angles) (hy : A y * L y ^ 2 ≠ 0) :
      f.G y = c y * (phaseP y - 1) + d y * (phaseW y - 1) := by
    change A y * U y ^ 2 + (B y + U y) * v y = _
    have hWg : d y * (phaseW y - 1) = A y * L y ^ 2 + (B y + L y) * v y := by
      let X := A y * L y ^ 2
      let Z := v y * (B y + L y)
      change -X * (-Z / X - 1) = X + (B y + L y) * v y
      have h : X * (Z / X) = Z := by rw [mul_comm, div_mul_cancel₀ _ hy]
      calc
        _ = X + X * (Z / X) := by ring
        _ = _ := by rw [h]; unfold Z; ring
    have hPg : c y * (phaseP y - 1) = (U y - L y) * (A y * (U y + L y) + v y) := by
      unfold c
      have haux : -(U y * (phaseP y + 1)) * (phaseP y - 1) = U y - L y := by
        rw [← hUL y]
        ring
      linear_combination (A y * (U y + L y) + v y) * haux
    rw [hWg, hPg]
    ring
  have hn : (fun y => A y * L y ^ 2) x ≠ 0 := hd₀
  have hnear := ((hAd.mul (hLd.pow 2)).continuousAt.eventually_ne hn)
  have hGnear : f.G =ᶠ[𝓝 x] (fun y => c y * (phaseP y - 1) + d y * (phaseW y - 1)) := by
    filter_upwards [hnear] with y hy
    exact hFG y hy
  have hGd := ((hCd.hasFDerivAt.mul (hPd.hasFDerivAt.sub_const 1)).add
    (hDd.hasFDerivAt.mul (hWd.hasFDerivAt.sub_const 1))).congr_of_eventuallyEq hGnear
  have hFd : DifferentiableAt ℝ f.F x := hPd.sub_const 1
  have hF' (y : Angles) : fderiv ℝ f.F x y = fderiv ℝ phaseP x y :=
    congrArg (fun J : Angles →L[ℝ] ℂ => J y) (hPd.hasFDerivAt.sub_const 1).fderiv
  have hG' (y : Angles) :
      fderiv ℝ f.G x y = c x * fderiv ℝ phaseP x y + d x * fderiv ℝ phaseW x y := by
    have h := congrArg (fun J : Angles →L[ℝ] ℂ => J y) hGd.fderiv
    change fderiv ℝ f.G x y =
      (c x * fderiv ℝ phaseP x y + (phaseP x - 1) * fderiv ℝ c x y) +
        (d x * fderiv ℝ phaseW x y + (phaseW x - 1) * fderiv ℝ d x y) at h
    simpa only [hP, hW, sub_self, zero_mul, add_zero] using h
  have hJ : realJacobian f x =
      Complex.normSq (d x) * ((Real.sin (x 0) / lengthR x) *
        (deriv intersectionPolynomial (lengthR x) / (2 * lengthR x ^ 10) *
          (Real.sin (x 1) / lengthR x))) := by
    rw [realJacobian_eq_fderiv_det f x hFd hGd.differentiableAt,
      ← residualMatrix_det f.F f.G x hFd hGd.differentiableAt,
      residualMatrix_transform_det f.F f.G phaseP phaseW x (c x) (d x) hF' hG',
      residualMatrix_phase_det x hF hG]
  have ho : intersectionOrientation x = outerRadius * (Real.sin (x 0) * Real.sin (x 1)) := by
    unfold intersectionOrientation
    rw [im_anglePoint, im_anglePoint]
    simp
    ring
  have hs : Real.sin (x 0) * Real.sin (x 1) ≠ 0 := by
    intro he
    have h : 0 < (f.Q x).re * intersectionOrientation x :=
      pointQ_re_mul_pos_at_zero (norm_anglePoint_outer x) (norm_anglePoint_one outerRadius x)
        (norm_anglePoint_two outerRadius x) (norm_anglePoint_three outerRadius x) hF hG
    rw [ho, he, mul_zero, mul_zero] at h
    exact (lt_irrefl 0) h
  change 0 < realJacobian f x * _
  rw [hJ, ho]
  have hdp : 0 < Complex.normSq (d x) := Complex.normSq_pos.mpr (neg_ne_zero.mpr hd₀)
  have hR : 0 < outerRadius := zero_lt_one.trans one_lt_outerRadius
  have hDeriv := intersectionPolynomial_deriv_pos hRange
  calc
    0 < (Complex.normSq (d x) * deriv intersectionPolynomial (lengthR x) /
        (2 * lengthR x ^ 12)) * outerRadius * (Real.sin (x 0) * Real.sin (x 1)) ^ 2 := by
      positivity
    _ = _ := by ring

theorem pairing_angularAverage_eq :
    angularAverage (angleFunctions outerRadius) = 4 / (3 * (Real.pi : ℂ) ^ 2) :=
  angularAverage_eq_of_intersection_orientation fun x _ => pairing_realJacobian_orientation x

end Lean360
