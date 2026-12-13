import Lean360.LocalizationDeterminant
import Lean360.PairingDeformation

open MeasureTheory Filter Set
open scoped Topology

namespace Lean360

attribute [local instance] continuousSMulRealComplex

private theorem real_sign_eq_div_abs {x : ℝ} (hx : x ≠ 0) : Real.sign x = x / |x| := by
  rcases hx.lt_or_gt with hn | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    field_simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, div_self hx]

set_option maxRecDepth 4096 in
private theorem tendsto_integral_deformation
    (z : Angles → ComplexCoordinates 5) (hz : ContDiff ℝ 2 z)
    (Z : Finset Angles) (hZ : ∀ x ∈ closedAngularBox, quadricResidual z x = 0 ↔ x ∈ Z)
    (hInt : ∀ x ∈ Z, x ∈ interior closedAngularBox)
    (hDet : ∀ x ∈ Z, (fderiv ℝ (quadricResidual z) x).det ≠ 0) :
    Tendsto (fun t : ℝ => ∫ x in angularBox,
      quadricPullback (fun y => deformQuadric (z y) t) x coordinateVector)
      atTop (𝓝 (∑ x ∈ Z, (radialMass / |(fderiv ℝ (quadricResidual z) x).det|) •
        (localizationCoefficients z x).2.2)) := by
  let K := closedAngularBox
  let f := quadricResidual z
  let g₀ (x : Angles) := (localizationCoefficients z x).1
  let g₁ (x : Angles) := (localizationCoefficients z x).2.1
  let g₂ (x : Angles) := (localizationCoefficients z x).2.2
  have hK : IsCompact K := isCompact_Icc
  have hf : ContDiff ℝ 1 f :=
    (contDiff_realParts (contDiff_pi.mp hz 3) (contDiff_pi.mp hz 4)).of_le (by decide)
  have hcoef := continuous_localizationCoefficients hz
  have hg₀ : Continuous g₀ := hcoef.fst
  have hg₁ : Continuous g₁ := hcoef.snd.fst
  have hg₂ : Continuous g₂ := hcoef.snd.snd
  let kernel (t : ℝ) (x : Angles) := t ^ 4 * radialKernel (t • f x)
  let I (g : Angles → ℂ) (t : ℝ) := ∫ x in K, kernel t x • g x
  have hLim (g : Angles → ℂ) (hg : Continuous g) :=
    tendsto_scaled_at_regular_zeros K hK f hf g hg Z hZ hInt hDet
  have hPow (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun t : ℝ => t⁻¹ ^ k) atTop (𝓝 0) := by
    have hi : Tendsto (Inv.inv : ℝ → ℝ) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [zero_pow hk] using hi.pow k
  have hpowC (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun t : ℝ => ((t⁻¹ ^ k : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp (hPow k hk)
  have h₀ := (hpowC 4 (by decide)).mul (hLim g₀ hg₀)
  have h₁ := (hpowC 2 (by decide)).mul (hLim g₁ hg₁)
  have h₂ := hLim g₂ hg₂
  have h := (h₀.add h₁).add h₂
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change (t⁻¹ ^ 4 • I g₀ t + t⁻¹ ^ 2 • I g₁ t) + I g₂ t =
    ∫ x in angularBox, quadricPullback (fun y => deformQuadric (z y) t) x coordinateVector
  rw [setIntegral_congr_set angularBox_ae_eq_closed]
  change _ = ∫ x in K, _
  have hck : Continuous (kernel t) :=
    continuous_const.mul (continuous_radialKernel.comp (continuous_const.smul hf.continuous))
  have hi (g : Angles → ℂ) (hg : Continuous g) : IntegrableOn (fun x => kernel t x • g x) K :=
    ((hck.smul hg).continuousOn.integrableOn_compact hK)
  let u (x : Angles) := t⁻¹ ^ 4 • (kernel t x • g₀ x)
  let v (x : Angles) := t⁻¹ ^ 2 • (kernel t x • g₁ x)
  let w (x : Angles) := kernel t x • g₂ x
  have hi₀ : IntegrableOn u K := (continuous_const.smul (hck.smul hg₀)).continuousOn.integrableOn_compact hK
  have hi₁ : IntegrableOn v K := (continuous_const.smul (hck.smul hg₁)).continuousOn.integrableOn_compact hK
  calc
    t⁻¹ ^ 4 • I g₀ t + t⁻¹ ^ 2 • I g₁ t + I g₂ t =
      (∫ x in K, u x) + (∫ x in K, v x) + (∫ x in K, w x) :=
      congrArg₂ (fun a b : ℂ => a + b + I g₂ t)
        (integral_const_mul ((t⁻¹ ^ 4 : ℝ) : ℂ) (fun x => kernel t x • g₀ x)
          (μ := volume.restrict K)).symm
        (integral_const_mul ((t⁻¹ ^ 2 : ℝ) : ℂ) (fun x => kernel t x • g₁ x)
          (μ := volume.restrict K)).symm
    _ = ∫ x in K, u x + v x + w x :=
      ((integral_add (hi₀.add hi₁) (hi _ hg₂)).trans
        (congrArg (fun a : ℂ => a + (∫ x in K, w x)) (integral_add hi₀ hi₁))).symm
    _ = _ := setIntegral_congr_fun hK.measurableSet ?_
  intro x _
  change t⁻¹ ^ 4 • (kernel t x • g₀ x) + t⁻¹ ^ 2 • (kernel t x • g₁ x) +
    kernel t x • g₂ x = quadricPullback (fun y => deformQuadric (z y) t) x coordinateVector
  rw [quadricPullback_deform_eq z hz]
  change ((t⁻¹ ^ 4 : ℝ) : ℂ) * ((kernel t x : ℂ) * g₀ x) +
      ((t⁻¹ ^ 2 : ℝ) : ℂ) * ((kernel t x : ℂ) * g₁ x) + (kernel t x : ℂ) * g₂ x =
    (radialKernel (t • f x) : ℂ) * (g₀ x + (t : ℂ) ^ 2 * g₁ x + (t : ℂ) ^ 4 * g₂ x)
  simp only [kernel, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

set_option maxRecDepth 4096 in
theorem pairingAverage_eq_intersectionSum
    (Z : Finset Angles)
    (hZ : ∀ x ∈ closedAngularBox,
      (angleFunctions outerRadius).F x = 0 ∧ (angleFunctions outerRadius).G x = 0 ↔ x ∈ Z)
    (hInt : ∀ x ∈ Z, x ∈ interior closedAngularBox)
    (hDet : ∀ x ∈ Z, realJacobian (angleFunctions outerRadius) x ≠ 0) :
    angularAverage (angleFunctions outerRadius) =
      intersectionSum (angleFunctions outerRadius) Z := by
  let a := angleFunctions outerRadius
  let z := normalizedPairing
  have hF : (fun x => z x 3) = a.F := by
    funext x
    change (a.Y x)⁻¹ ^ (0 : ℕ) * a.F x = _
    simp
  have hG : (fun x => z x 4) = a.G := by
    funext x
    change (a.Y x)⁻¹ ^ (0 : ℕ) * a.G x = _
    simp
  have hres : quadricResidual z = realParts a.F a.G := by rw [quadricResidual, hF, hG]
  have hp (x : Angles) : z x 0 = a.Q x / a.Y x := by
    change (a.Y x)⁻¹ ^ (1 : ℕ) * a.Q x = a.Q x / a.Y x
    rw [pow_one, div_eq_mul_inv, mul_comm]
  have hz : ContDiff ℝ 2 z := smooth_normalizedPairing
  have hC₁ : ContDiff ℝ 2 a.F := hF ▸ contDiff_pi.mp hz 3
  have hC₂ : ContDiff ℝ 2 a.G := hG ▸ contDiff_pi.mp hz 4
  have hJ (x : Angles) : realJacobian a x = (fderiv ℝ (quadricResidual z) x).det := by
    rw [hres]
    exact realJacobian_eq_fderiv_det a x ((hC₁.differentiable (by decide)) x)
      ((hC₂.differentiable (by decide)) x)
  have hz' (x : Angles) (hx : x ∈ closedAngularBox) :
      quadricResidual z x = 0 ↔ x ∈ Z := by
    rw [quadricResidual_eq_zero]
    exact (show z x 3 = 0 ∧ z x 4 = 0 ↔ a.F x = 0 ∧ a.G x = 0 by
      rw [congrFun hF x, congrFun hG x]).trans (hZ x hx)
  have hD (x : Angles) (hx : x ∈ Z) : (fderiv ℝ (quadricResidual z) x).det ≠ 0 :=
    hJ x ▸ hDet x hx
  have hl := tendsto_integral_deformation z hz Z hz' hInt hD
  let C := (2 * (Real.pi : ℂ)) ^ (4 : ℕ)
  have ht := hl.div_const C
  have hc : (fun t : ℝ => (∫ x in angularBox,
      quadricPullback (fun y => deformQuadric (z y) t) x coordinateVector) / C) =ᶠ[atTop]
      fun _ => angularAverage a := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (angularAverage_eq_deformation ht).symm
  have h := tendsto_nhds_unique (ht.congr' hc) tendsto_const_nhds
  change angularAverage a = intersectionSum a Z
  rw [← h, intersectionSum, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  have hFG := (quadricResidual_eq_zero z x).1 ((hz' x (interior_subset (hInt x hx))).2 hx)
  rw [localizationCoefficients_at_zero z x hz hFG.1 hFG.2, ← hJ, hp, real_sign_eq_div_abs (hDet x hx)]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD' : ((|realJacobian a x| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hDet x hx))
  let p := a.Q x / a.Y x
  change ((radialMass / |realJacobian a x| : ℝ) : ℂ) * (4 * p * (realJacobian a x : ℂ)) / C =
    p * (((realJacobian a x / |realJacobian a x|) : ℝ) : ℂ) /
      (3 * (Real.pi : ℂ) ^ 2)
  simp only [radialMass, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, C,
    Complex.ofReal_ofNat]
  field_simp [hπ, hD']
  ring

end Lean360
