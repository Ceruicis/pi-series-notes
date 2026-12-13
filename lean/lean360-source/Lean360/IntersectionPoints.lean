import Lean360.IntersectionRadius
import Lean360.AngularHomotopy

open Set

namespace Lean360

private noncomputable def upperOrLower (R a : ℝ) (s : Bool) : ℂ :=
  ⟨a, if s then Real.sqrt (R ^ 2 - a ^ 2) else -Real.sqrt (R ^ 2 - a ^ 2)⟩

private theorem radius_pos_of_re_between {R a : ℝ} (h : |a| < R) :
    0 < R ^ 2 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]

private theorem norm_upperOrLower {R a : ℝ} (h : |a| < R) (s : Bool) :
    ‖upperOrLower R a s‖ = R := by
  have hR := (abs_nonneg a).trans_lt h
  have hp := radius_pos_of_re_between h
  have hs := Real.sq_sqrt hp.le
  apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases s <;> change a * a + _ = R ^ 2 <;>
    simp [upperOrLower, ← sq, hs]

private theorem im_upperOrLower_ne_zero {R a : ℝ} (h : |a| < R) (s : Bool) :
    (upperOrLower R a s).im ≠ 0 := by
  have hs := (Real.sqrt_pos.2 (radius_pos_of_re_between h)).ne'
  cases s <;> simp [upperOrLower, hs]

private theorem upperOrLower_injective {R a : ℝ} (h : |a| < R) :
    Function.Injective (upperOrLower R a) := by
  intro s t he
  have hp := Real.sqrt_pos.2 (radius_pos_of_re_between h)
  have hi := congrArg Complex.im he
  cases s <;> cases t <;> simp [upperOrLower] at hi ⊢ <;> linarith

private theorem exists_upperOrLower {R a : ℝ} {z : ℂ} (hn : ‖z‖ = R) (ha : z.re = a) :
    ∃ s, z = upperOrLower R a s := by
  have hs := Complex.sq_norm z
  rw [hn, Complex.normSq_apply, ha] at hs
  have hi : z.im ^ 2 = R ^ 2 - a ^ 2 := by nlinarith only [hs]
  have h := Real.sqrt_sq_eq_abs z.im
  rw [hi] at h
  by_cases hsign : 0 ≤ z.im
  · exact ⟨true, Complex.ext ha (by simpa [upperOrLower, abs_of_nonneg hsign] using h.symm)⟩
  · refine ⟨false, Complex.ext ha ?_⟩
    simpa [upperOrLower, abs_of_neg (lt_of_not_ge hsign)] using congrArg Neg.neg h.symm

private noncomputable def qRe (l : ℝ) := outerRadius * (l - ellipseHalfWidth)
private noncomputable def rRe (l : ℝ) := 1 - l ^ 2 / 2

private theorem re_q_of_normA {q : ℂ} {l : ℝ} (hq : ‖q‖ = outerRadius)
    (hA : ‖circleA q‖ = 2 * l) : q.re = qRe l := by
  have h := norm_circleA_at_radius hq
  rw [hA] at h
  exact ((div_eq_iff (by norm_num [outerRadius] : outerRadius ≠ 0)).1
    (show q.re / outerRadius = l - ellipseHalfWidth by linarith)).trans (mul_comm _ _)

private theorem qRe_bounds {l : ℝ} (hl : l ∈ Ioo 1 (101 / 100)) : |qRe l| < outerRadius := by
  rw [abs_lt]
  norm_num [qRe, outerRadius, ellipseHalfWidth] at *
  constructor <;> linarith [hl.1, hl.2]

private theorem rRe_bounds {l : ℝ} (hl : l ∈ Ioo 1 (101 / 100)) : |rRe l| < 1 := by
  rw [abs_lt]
  unfold rRe
  have hp : l ^ 2 ≤ (101 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hl.1]) hl.2.le _
  constructor <;> nlinarith [hl.1, hl.2]

private noncomputable def pointU (q r : ℂ) := circleA q / (r - 1)
private noncomputable def pointV (q : ℂ) (l : ℝ) :=
  -(circleA q * ((l ^ 4 : ℝ) : ℂ)) / (circleB q - ((l ^ 2 : ℝ) : ℂ))

private theorem pointV_norm_and_re {q : ℂ} (hq : ‖q‖ = outerRadius)
    {l : ℝ} (hl : l ∈ Ioo 1 (101 / 100)) (he : intersectionPolynomial l = 0)
    (hA : ‖circleA q‖ = 2 * l) : ‖pointV q l‖ = 2 ∧ (pointV q l).re < 0 := by
  have hl₀ := zero_lt_one.trans hl.1
  have hsq := intersectionPolynomial_eq_norm_sub hq hA
  have hns : ‖circleB q - ((l ^ 2 : ℝ) : ℂ)‖ = l ^ 5 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg hl₀.le _)).mp
    rw [← pow_mul, show 5 * 2 = (10 : ℕ) by decide]
    linarith only [he, hsq]
  have hc : 29 / 10 < 4 - l ^ 2 := by
    have ht : l ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by gcongr; exact hl.2.le
    linarith
  have hAre : 19 / 10 < (circleA q).re := by
    rw [re_circleA_at_radius hq hA]
    norm_num [ellipseHalfWidth, outerRadius]
    linarith [hl.1]
  have hB : circleB q = 4 - circleA q := eq_sub_of_add_eq' (circleA_add_circleB q)
  constructor
  · rw [pointV, norm_div, norm_neg, norm_mul, hA, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl₀.le _), hns, pow_succ']
    field_simp
  · let A := circleA q
    let c := 4 - l ^ 2
    have hcp : 19 / 10 * (29 / 10 : ℝ) < A.re * c :=
      mul_lt_mul_of_pos_of_nonneg' hAre hc.le (by norm_num) (by
        change 0 ≤ (circleA q).re
        linarith only [hAre])
    have hA₂ : ‖A‖ ^ 2 ≤ (202 / 100 : ℝ) ^ 2 := by
      rw [show ‖A‖ = 2 * l from hA]
      gcongr
      linarith [hl.2]
    have hnum : 0 < A.re * c - ‖A‖ ^ 2 := by linarith
    have hden : (c : ℂ) - A = circleB q - ((l ^ 2 : ℝ) : ℂ) := by
      rw [hB]
      push_cast [c, A]
      ring
    have hnorm : 0 < Complex.normSq ((c : ℂ) - A) := by
      rw [hden, Complex.normSq_eq_norm_sq, hns]
      positivity
    have hp : (0 : ℝ) < l ^ 4 := pow_pos hl₀ _
    rw [pointV, ← hden, Complex.div_re, Complex.neg_re, Complex.neg_im, ← add_div]
    apply div_neg_of_neg_of_pos _ hnorm
    change -(A * ((l ^ 4 : ℝ) : ℂ)).re * _ + -(A * ((l ^ 4 : ℝ) : ℂ)).im * _ < 0
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, mul_zero, sub_zero, zero_sub]
    rw [Complex.sq_norm, Complex.normSq_apply] at hnum
    nlinarith only [mul_pos hp hnum]

private theorem constructed_zero {q r : ℂ} {l : ℝ}
    (hq : ‖q‖ = outerRadius) (hr : ‖r‖ = 1) (hl : l ∈ Ioo 1 (101 / 100))
    (he : intersectionPolynomial l = 0) (hqr : q.re = qRe l) (hrr : r.re = rRe l) :
    let u := pointU q r
    let v := pointV q l
    ‖u‖ = 2 ∧ ‖v‖ = 2 ∧ u ≠ 2 ∧ v ≠ 2 ∧
      (pairingData q r u v).F = 0 ∧ (pairingData q r u v).G = 0 := by
  dsimp only
  let u := pointU q r
  let v := pointV q l
  have hp := zero_lt_one.trans hl.1
  have hA : ‖circleA q‖ = 2 * l := by
    rw [norm_circleA_at_radius hq, hqr]
    unfold qRe
    field_simp [show outerRadius ≠ 0 by norm_num [outerRadius]]
    ring
  have hA0 : circleA q ≠ 0 := norm_pos_iff.mp (by rw [hA]; positivity)
  have hlen : ‖r - 1‖ = l := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [norm_unit_sub_one_sq hr, hrr]
    unfold rRe
    ring
  have hr₁ : r - 1 ≠ 0 := norm_pos_iff.mp (hlen.symm ▸ hp)
  have hr₀ : r ≠ 0 := norm_pos_iff.mp (by rw [hr]; norm_num)
  have hmul : (r - 1) * u = circleA q := by
    unfold u pointU
    field_simp
  have hu : ‖u‖ = 2 := by
    change ‖pointU q r‖ = 2
    rw [pointU, norm_div, hA, hlen]
    field_simp
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hUne : u ≠ 2 := by
    intro h
    have h' := congrArg Complex.re (h ▸ hmul : (r - 1) * (2 : ℂ) = circleA q)
    norm_num [Complex.mul_re, Complex.sub_re, Complex.sub_im, hrr, rRe] at h'
    rw [re_circleA_at_radius hq hA] at h'
    norm_num [ellipseHalfWidth, outerRadius] at h'
    nlinarith [hl.1, hl.2]
  obtain ⟨hv, hVre⟩ := pointV_norm_and_re hq hl he hA
  have hVne : v ≠ 2 := by
    intro h
    change v.re < 0 at hVre
    norm_num [h] at hVre
  have hU : (pairingData q r u v).U = -((l ^ 2 : ℝ) : ℂ) := by
    change circleA q ^ 2 / (r * u ^ 2) = _
    rw [← hmul, show ((r - 1) * u) ^ 2 / (r * u ^ 2) = (r - 1) ^ 2 / r by field_simp,
      unit_sub_one_sq_div hr, hlen]
  have hB₀ : circleB q - ((l ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    unfold pointV at hv
    rw [h] at hv
    norm_num at hv
  refine ⟨hu, hv, hUne, hVne, ?_, ?_⟩
  · change (r - 1) * u / circleA q - 1 = 0
    simp [hmul, hA0]
  · change circleA q * (pairingData q r u v).U ^ 2 +
      (circleB q + (pairingData q r u v).U) * v = 0
    rw [hU, neg_pow_two, ← Complex.ofReal_pow, ← pow_mul, ← sub_eq_add_neg]
    change _ + (circleB q - ((l ^ 2 : ℝ) : ℂ)) *
      (-(circleA q * ((l ^ 4 : ℝ) : ℂ)) / (circleB q - ((l ^ 2 : ℝ) : ℂ))) = 0
    field_simp
    ring

private theorem exists_interior_angle {R : ℝ} {z : ℂ}
    (hn : ‖z‖ = R) (hz : z ≠ R) :
    ∃ x ∈ Ioo (0 : ℝ) (2 * Real.pi), circleMap 0 R x = z := by
  have he : circleMap 0 R z.arg = z := by
    rw [circleMap_zero, ← hn, Complex.norm_mul_exp_arg_mul_I]
  have ha₀ : z.arg ≠ 0 := by
    intro h
    apply hz
    simpa [h, circleMap_zero] using he.symm
  have hpπ := Real.pi_pos
  by_cases ha : 0 < z.arg
  · exact ⟨z.arg, ⟨ha, by linarith [Complex.arg_le_pi z]⟩, he⟩
  · refine ⟨z.arg + 2 * Real.pi, ⟨?_, ?_⟩, (periodic_circleMap 0 R _).trans he⟩
    · linarith [Complex.neg_pi_lt_arg z]
    · linarith [lt_of_le_of_ne (le_of_not_gt ha) ha₀]

private theorem anglePoint_eq_circleMap (θ : Angles) (i : Fin 4) :
    anglePoint outerRadius θ i = circleMap 0 (![outerRadius, 1, 2, 2] i) (θ i) := by
  rw [circleMap_zero, anglePoint, mul_comm Complex.I]

private theorem closedAngularBox_eq_pi :
    closedAngularBox =
      Set.pi univ (fun _ : Fin 4 => Icc (0 : ℝ) (2 * Real.pi)) := by
  ext θ
  simp only [closedAngularBox, mem_Icc, Pi.le_def, mem_pi, mem_univ, true_implies]
  exact forall_and.symm

private theorem mem_interior_closedAngularBox {θ : Angles}
    (h : ∀ i : Fin 4, θ i ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    θ ∈ interior closedAngularBox := by
  rw [closedAngularBox_eq_pi, interior_pi_set Set.finite_univ]
  exact fun i _ => by simpa only [interior_Icc] using h i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem pairing_intersection_count :
    ∃ Z : Finset Angles, Z.card = 4 ∧
      (∀ x ∈ closedAngularBox, (angleFunctions outerRadius).F x = 0 ∧
        (angleFunctions outerRadius).G x = 0 ↔ x ∈ Z) ∧
      (∀ x ∈ Z, x ∈ interior closedAngularBox) := by
  classical
  obtain ⟨l, ⟨hl₀, hlp⟩, hunique⟩ := intersectionPolynomial_unique_root
  have hl := intersectionPolynomial_root_bounds hl₀ hlp
  let q (s : Bool) := upperOrLower outerRadius (qRe l) s
  let r (s : Bool) := upperOrLower 1 (rRe l) s
  let w (s : Bool × Bool) : Fin 4 → ℂ :=
    ![q s.1, r s.2, pointU (q s.1) (r s.2), pointV (q s.1) l]
  let rad : Fin 4 → ℝ := ![outerRadius, 1, 2, 2]
  have hq (s : Bool) : ‖q s‖ = outerRadius := norm_upperOrLower (qRe_bounds hl) s
  have hr (s : Bool) : ‖r s‖ = 1 := norm_upperOrLower (rRe_bounds hl) s
  have hw (s : Bool × Bool) := constructed_zero (hq s.1) (hr s.2) hl hlp
    (show (q s.1).re = qRe l from rfl) (show (r s.2).re = rRe l from rfl)
  have lift (s : Bool × Bool) (i : Fin 4) :
      ∃ x ∈ Ioo (0 : ℝ) (2 * Real.pi), circleMap 0 (rad i) x = w s i := by
    apply exists_interior_angle
    · fin_cases i
      · exact hq s.1
      · exact hr s.2
      · exact (hw s).1
      · exact (hw s).2.1
    · fin_cases i
      · intro he
        exact im_upperOrLower_ne_zero (qRe_bounds hl) s.1 (congrArg Complex.im he)
      · intro he
        exact im_upperOrLower_ne_zero (rRe_bounds hl) s.2 (congrArg Complex.im he)
      · exact (hw s).2.2.1
      · exact (hw s).2.2.2.1
  choose angle ha hav using lift
  replace hav (s : Bool × Bool) (i : Fin 4) :
      anglePoint outerRadius (angle s) i = w s i := (anglePoint_eq_circleMap _ _).trans (hav s i)
  have hzero (s : Bool × Bool) : (angleFunctions outerRadius).F (angle s) = 0 ∧
      (angleFunctions outerRadius).G (angle s) = 0 := by
    simp only [angleFunctions, angleData, hav]
    exact (hw s).2.2.2.2
  have hinj : Function.Injective angle := by
    intro s t h
    have he (i : Fin 4) : w s i = w t i := by
      rw [← hav, ← hav, h]
    exact Prod.ext (upperOrLower_injective (qRe_bounds hl) (he 0))
      (upperOrLower_injective (rRe_bounds hl) (he 1))
  refine ⟨Finset.univ.image angle, ?_, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr hinj.injOn]
    decide
  · intro x hx
    constructor
    · rintro ⟨hxf, hxg⟩
      let Q := anglePoint outerRadius x 0
      let R := anglePoint outerRadius x 1
      let U := anglePoint outerRadius x 2
      let V := anglePoint outerRadius x 3
      have hqn : ‖Q‖ = outerRadius := norm_anglePoint_outer x
      have hrn : ‖R‖ = 1 := norm_anglePoint_one outerRadius x
      obtain ⟨hxrad, hxe, hxa, hxu, hxv⟩ := pairing_zero_coordinates hqn hrn
        (norm_anglePoint_two outerRadius x) (norm_anglePoint_three outerRadius x) hxf hxg
      have hlen : ‖R - 1‖ = l :=
        hunique _ ⟨⟨by positivity, hxrad.2.le.trans (by norm_num)⟩, hxe⟩
      have hqre : Q.re = qRe l := by rw [← hlen]; exact re_q_of_normA hqn hxa
      have hrre : R.re = rRe l := by
        have h := norm_unit_sub_one_sq hrn
        rw [hlen] at h
        unfold rRe
        linarith
      obtain ⟨b, hb⟩ := exists_upperOrLower hqn hqre
      obtain ⟨c, hc⟩ := exists_upperOrLower hrn hrre
      have hu : U = pointU (q b) (r c) := by
        change U = pointU Q R at hxu
        rw [hxu, hb, hc]
      have hv : V = pointV (q b) l := by
        change V = pointV Q ‖R - 1‖ at hxv
        rw [hxv, hb, hlen]
      have hp (i : Fin 4) : anglePoint outerRadius x i = w (b, c) i := by
        fin_cases i
        · exact hb
        · exact hc
        · exact hu
        · exact hv
      have hx' : angle (b, c) = x := by
        funext i
        have hb₀ : 0 ≤ x i := hx.1 i
        have hb₁ : x i ≤ 2 * Real.pi := hx.2 i
        apply eq_of_circleMap_eq (c := 0) (R := rad i)
        · fin_cases i <;> norm_num [rad, outerRadius]
        · rw [abs_lt]
          constructor <;> linarith [(ha (b, c) i).1, (ha (b, c) i).2]
        · simpa only [anglePoint_eq_circleMap] using (hav (b, c) i).trans (hp i).symm
      exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, hx'⟩
    · intro hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      exact hzero s
  · intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_interior_closedAngularBox (ha s)

private theorem cayley_outer {q : ℂ} (hq : ‖q‖ = outerRadius) :
    let D := Complex.normSq (q + 1)
    (((q - 1) / (q + 1)).re = (outerRadius ^ 2 - 1) / D) ∧
      (((q - 1) / (q + 1)).im = 2 * q.im / D) := by
  have hn := Complex.sq_norm q
  rw [hq, Complex.normSq_apply] at hn
  simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, add_zero, sub_zero, ← add_div, ← sub_div]
  constructor
  · congr 1
    nlinarith only [hn]
  · congr 1
    ring

private theorem cayley_unit {r : ℂ} (hr : ‖r‖ = 1) :
    (((r + 1) / (r - 1)).re = 0) ∧
      (((r + 1) / (r - 1)).im = -2 * r.im / ‖r - 1‖ ^ 2) := by
  have hn := Complex.sq_norm r
  rw [hr, Complex.normSq_apply] at hn
  simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, add_zero, sub_zero, ← add_div, ← sub_div,
    Complex.sq_norm]
  constructor
  · rw [show (r.re + 1) * (r.re - 1) + r.im * r.im = 0 by nlinarith only [hn], zero_div]
  · congr 1
    ring

set_option maxRecDepth 4096 in
theorem pointQ_re_mul_pos_at_zero {q r u v : ℂ} (hq : ‖q‖ = outerRadius) (hr : ‖r‖ = 1)
    (hu : ‖u‖ = 2) (hv : ‖v‖ = 2)
    (hF : (pairingData q r u v).F = 0) (hG : (pairingData q r u v).G = 0) :
    0 < (pointQ q r u v).re * (q.im * r.im) := by
  let l := ‖r - 1‖
  obtain ⟨hl, hf, hA, hU, hV⟩ := pairing_zero_coordinates hq hr hu hv hF hG
  change l ∈ Ioo 1 (101 / 100) at hl
  have hpos : 0 < l := zero_lt_one.trans hl.1
  change ‖circleA q‖ = 2 * l at hA
  have ha0 : circleA q ≠ 0 := norm_pos_iff.mp (by rw [hA]; positivity)
  have hr1 : r - 1 ≠ 0 := norm_pos_iff.mp hpos
  have hr0 : r ≠ 0 := norm_pos_iff.mp (by rw [hr]; norm_num)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hMul : (r - 1) * u = circleA q := by
    have h : (r - 1) * u / circleA q = 1 := sub_eq_zero.mp hF
    simpa using (div_eq_iff ha0).1 h
  have heU : (pairingData q r u v).U = -((l ^ 2 : ℝ) : ℂ) := by
    change circleA q ^ 2 / (r * u ^ 2) = _
    rw [← hMul, show ((r - 1) * u) ^ 2 / (r * u ^ 2) = (r - 1) ^ 2 / r by field_simp]
    exact unit_sub_one_sq_div hr
  let J := (pairingData q r u v).J
  have heJ : J = 4 + (((l ^ 2 - 1 : ℝ)) : ℂ) * circleA q - v := by
    change circleB q - circleA q * (pairingData q r u v).U - v = _
    rw [heU, show circleB q = 4 - circleA q from eq_sub_of_add_eq' (circleA_add_circleB q)]
    push_cast
    ring
  have hAre : 0 < (circleA q).re := by
    rw [re_circleA_at_radius hq hA]
    norm_num [ellipseHalfWidth, outerRadius]
    linarith [hl.1]
  have hL : 0 ≤ l ^ 2 - 1 := by nlinarith [hl.1]
  have hL' : l ^ 2 - 1 ≤ 3 / 100 := by
    have h : l ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hpos.le hl.2.le _
    linarith
  have hvre : v.re < 0 := by
    change v = pointV q l at hV
    rw [hV]
    exact (pointV_norm_and_re hq hl hf hA).2
  have hJr : 4 < J.re := by
    rw [heJ]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, show (4 : ℂ).re = 4 by norm_num]
    linarith [mul_nonneg hL hAre.le]
  have hJi : |J.im| ≤ 3 := by
    rw [heJ]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_add, show (4 : ℂ).im = 0 by norm_num]
    have hA' : |(circleA q).im| ≤ 3 :=
      (Complex.abs_im_le_norm _).trans (by rw [hA]; linarith [hl.2])
    have hV' : |v.im| ≤ 2 := (Complex.abs_im_le_norm _).trans_eq hv
    calc
      _ ≤ |(l ^ 2 - 1) * (circleA q).im| + |v.im| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hL]
        have h := mul_le_mul hL' hA' (abs_nonneg _) (by norm_num)
        linarith
  have hqre : |q.re| < 1 / 10 := by
    rw [re_q_of_normA hq hA, abs_lt]
    norm_num [qRe, ellipseHalfWidth, outerRadius]
    constructor <;> linarith [hl.1, hl.2]
  have hqi : (9 / 10 : ℝ) < |q.im| := by
    have h := Complex.sq_norm q
    rw [hq, Complex.normSq_apply] at h
    have hre := pow_le_pow_left₀ (abs_nonneg _) hqre.le 2
    rw [sq_abs] at hre
    apply (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    norm_num [outerRadius] at h
    nlinarith only [h, hre]
  have hri : r.im ≠ 0 := by
    have hre : r.re = rRe l := by
      have h := norm_unit_sub_one_sq hr
      change l ^ 2 = _ at h
      unfold rRe
      linarith
    have hh := (abs_lt.mp (rRe_bounds hl))
    have h := Complex.sq_norm r
    rw [hr, Complex.normSq_apply, hre] at h
    intro hn
    rw [hn, mul_zero, add_zero] at h
    have hmul := mul_pos (show 0 < 1 - rRe l by linarith [hh.2])
      (show 0 < 1 + rRe l by linarith [hh.1])
    nlinarith only [h, hmul]
  let L := 2 * q.im * J.re + (outerRadius ^ 2 - 1) * J.im
  have hs : |(outerRadius ^ 2 - 1) * J.im| < 1 := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hJi (abs_nonneg (outerRadius ^ 2 - 1))
    exact hh.trans_lt (by norm_num [outerRadius])
  have hLsign : 0 < q.im * L := by
    by_cases hq_pos : 0 ≤ q.im
    · rw [abs_of_nonneg hq_pos] at hqi
      have h := mul_lt_mul_of_pos_of_nonneg' hqi hJr.le (by norm_num) hq_pos
      have h' : 0 < L := by
        dsimp [L]
        linarith [(abs_lt.mp hs).1]
      exact mul_pos (by linarith) h'
    · have hq_neg := lt_of_not_ge hq_pos
      rw [abs_of_neg hq_neg] at hqi
      have h := mul_lt_mul_of_pos_of_nonneg' hqi hJr.le (by norm_num) (by linarith)
      have h' : L < 0 := by
        dsimp [L]
        linarith [(abs_lt.mp hs).2]
      exact mul_pos_of_neg_of_neg hq_neg h'
  have hq₁ : q + 1 ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_left hh] at hq
    norm_num [outerRadius] at hq
  let D := Complex.normSq (q + 1)
  have hd : 0 < D := Complex.normSq_pos.mpr hq₁
  have hQ : (pointQ q r u v).re = (2 / (D * l ^ 2)) * r.im * L := by
    have hC : (r + 1) * u / circleA q = (r + 1) / (r - 1) := by
      rw [hU]
      field_simp
    change (((q - 1) / (q + 1)) * ((r + 1) * u / circleA q) * J).re = _
    rw [hC, Complex.mul_re, Complex.mul_re, Complex.mul_im,
      (cayley_outer hq).1, (cayley_outer hq).2, (cayley_unit hr).1, (cayley_unit hr).2]
    simp only [L, D, l]
    field_simp
    ring
  rw [hQ]
  calc
    0 < (2 / (D * l ^ 2)) * r.im ^ 2 * (q.im * L) :=
      mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hri)) hLsign
    _ = _ := by ring

end Lean360
