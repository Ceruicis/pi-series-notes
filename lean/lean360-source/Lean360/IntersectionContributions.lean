import Lean360.IntersectionPoints
import Lean360.PairingLocalization

open Set

namespace Lean360

noncomputable def intersectionOrientation (x : Angles) : ℝ :=
  (anglePoint outerRadius x 0).im * (anglePoint outerRadius x 1).im

theorem pairing_Q_div_Y_eq_sign (x : Angles)
    (hF : (angleFunctions outerRadius).F x = 0)
    (hG : (angleFunctions outerRadius).G x = 0) :
    (angleFunctions outerRadius).Q x / (angleFunctions outerRadius).Y x =
      (Real.sign (intersectionOrientation x) : ℂ) := by
  let f := angleFunctions outerRadius
  have hY : 0 < (f.Y x).re := angle_Y_re_pos x
  have hY₀ : f.Y x ≠ 0 := by
    intro h
    simp [h] at hY
  have hQ : 0 < (f.Q x).re * intersectionOrientation x :=
    pointQ_re_mul_pos_at_zero (norm_anglePoint_outer x) (norm_anglePoint_one outerRadius x)
      (norm_anglePoint_two outerRadius x) (norm_anglePoint_three outerRadius x) hF hG
  have h := normalizedPairing_quadric x
  change ((f.Y x)⁻¹ ^ (1 : ℕ) * f.Q x) ^ 2 +
    ((f.Y x)⁻¹ ^ (0 : ℕ) * f.F x) * ((f.Y x)⁻¹ ^ (2 : ℕ) * f.M x) +
    ((f.Y x)⁻¹ ^ (0 : ℕ) * f.G x) * ((f.Y x)⁻¹ ^ (2 : ℕ) * f.N x) = 1 at h
  change f.F x = 0 at hF
  change f.G x = 0 at hG
  simp only [pow_one, pow_zero, one_mul, hF, hG, zero_mul, add_zero] at h
  let p := f.Q x / f.Y x
  have hp : p ^ 2 = 1 := by simpa [p, div_eq_mul_inv, mul_comm] using h
  have he : (p - 1) * (p + 1) = 0 := by linear_combination hp
  have hmul : p * f.Y x = f.Q x := div_mul_cancel₀ _ hY₀
  change p = _
  rcases mul_eq_zero.mp he with he | he
  · have hp' : p = 1 := sub_eq_zero.mp he
    have hq : f.Y x = f.Q x := by simpa [hp'] using hmul
    rw [← hq] at hQ
    have hj : 0 < intersectionOrientation x := pos_of_mul_pos_right hQ hY.le
    simp [hp', Real.sign_of_pos hj]
  · have hp' : p = -1 := eq_neg_of_add_eq_zero_left he
    have hq : -f.Y x = f.Q x := by simpa [hp'] using hmul
    rw [← hq, Complex.neg_re] at hQ
    have hj : intersectionOrientation x < 0 := by
      by_contra! hn
      exact hQ.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
    simp [hp', Real.sign_of_neg hj]

theorem angularAverage_eq_of_intersection_orientation
    (hOrientation : ∀ x ∈ closedAngularBox,
      (angleFunctions outerRadius).F x = 0 → (angleFunctions outerRadius).G x = 0 →
        0 < realJacobian (angleFunctions outerRadius) x * intersectionOrientation x) :
    angularAverage (angleFunctions outerRadius) = 4 / (3 * (Real.pi : ℂ) ^ 2) := by
  obtain ⟨Z, hcard, hZ, hInt⟩ := pairing_intersection_count
  let f := angleFunctions outerRadius
  have hzero (x : Angles) (hx : x ∈ Z) : f.F x = 0 ∧ f.G x = 0 :=
    (hZ x (interior_subset (hInt x hx))).2 hx
  have horient (x : Angles) (hx : x ∈ Z) :
      0 < realJacobian f x * intersectionOrientation x :=
    hOrientation x (interior_subset (hInt x hx)) (hzero x hx).1 (hzero x hx).2
  rw [pairingAverage_eq_intersectionSum Z hZ hInt (fun x hx hn => by
    have h := horient x hx
    rw [hn, zero_mul] at h
    exact (lt_irrefl 0) h)]
  apply intersectionSum_eq _ _ hcard
  intro x hx
  have hs := horient x hx
  have h := pairing_Q_div_Y_eq_sign x (hzero x hx).1 (hzero x hx).2
  change f.Q x / f.Y x * (Real.sign (realJacobian f x) : ℂ) = 1
  rw [h]
  rcases lt_or_gt_of_ne (show realJacobian f x ≠ 0 from fun hn => by
    rw [hn, zero_mul] at hs
    exact (lt_irrefl 0) hs) with hn | hp
  · have hneg : intersectionOrientation x < 0 := by
      by_contra! he
      exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le he)
    rw [Real.sign_of_neg hn, Real.sign_of_neg hneg]
    norm_num
  · rw [Real.sign_of_pos hp, Real.sign_of_pos (pos_of_mul_pos_right hs hp.le)]
    norm_num

end Lean360
