import Lean360.PairingRadius
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set

namespace Lean360

noncomputable def ellipseHalfWidth : ℝ := (outerRadius + outerRadius⁻¹) / 2

theorem one_lt_ellipseHalfWidth : 1 < ellipseHalfWidth := by
  norm_num [ellipseHalfWidth, outerRadius]

private def unperturbedRadius (x : ℝ) : ℝ :=
  x ^ 10 - (4 - 2 * x - x ^ 2) ^ 2

private noncomputable def radiusCorrection (x : ℝ) : ℝ :=
  4 * (4 - x ^ 2) * (ellipseHalfWidth - 1) * (ellipseHalfWidth + 1 - x)

noncomputable def intersectionPolynomial (l : ℝ) : ℝ :=
  unperturbedRadius l - radiusCorrection l

theorem intersectionPolynomial_explicit (l : ℝ) :
    intersectionPolynomial l = l ^ 10 - (4 - 2 * l - l ^ 2) ^ 2 -
      4 * (4 - l ^ 2) * (ellipseHalfWidth - 1) * (ellipseHalfWidth + 1 - l) := rfl

private theorem unperturbedRadius_hasDerivAt (x : ℝ) :
    HasDerivAt unperturbedRadius (10 * x ^ 9 + 4 * (1 + x) * (4 - 2 * x - x ^ 2)) x := by
  have hi := hasDerivAt_id x
  have hleft : HasDerivAt (fun x : ℝ => 4 - 2 * x - x ^ 2) (-2 - 2 * x) x := by
    convert (((hasDerivAt_const x (4 : ℝ)).sub (hi.const_mul 2)).sub (hi.pow 2)) using 1
    simp
  convert (hi.pow 10).sub (hleft.pow 2) using 1
  norm_num
  ring

private theorem unperturbedRadius_deriv_pos {x : ℝ} (hx : x ∈ Icc 1 2) :
    0 < deriv unperturbedRadius x := by
  have hx₁ : 1 ≤ x := hx.1
  have hx₂ : x ≤ 2 := hx.2
  have hp : x ^ 3 ≤ x ^ 9 := pow_le_pow_right₀ hx₁ (by decide)
  have hf : 0 ≤ (1 + x) * (4 - 2 * x) := mul_nonneg (by linarith) (by linarith)
  have hg : 0 ≤ (x - 1) * x ^ 2 := mul_nonneg (sub_nonneg.mpr hx₁) (sq_nonneg x)
  have hcube : 0 < x ^ 3 := by positivity
  rw [(unperturbedRadius_hasDerivAt x).deriv]
  nlinarith

private theorem unperturbedRadius_strictMono : StrictMonoOn unperturbedRadius (Icc 1 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) 2)
  · unfold unperturbedRadius
    exact (by fun_prop : Continuous fun x : ℝ => x ^ 10 - (4 - 2 * x - x ^ 2) ^ 2).continuousOn
  intro x hx
  exact unperturbedRadius_deriv_pos (interior_subset hx)

private theorem radiusCorrection_hasDerivAt (x : ℝ) :
    HasDerivAt radiusCorrection
      (-(4 * (ellipseHalfWidth - 1) * (4 - x ^ 2 + 2 * x * (ellipseHalfWidth + 1 - x)))) x := by
  have hx := hasDerivAt_id x
  have h₁ : HasDerivAt (fun x : ℝ => 4 - x ^ 2) (-(2 * x)) x := by
    convert (hasDerivAt_const x (4 : ℝ)).sub (hx.pow 2) using 1
    simp
  have h₂ : HasDerivAt (fun x : ℝ => ellipseHalfWidth + 1 - x) (-1) x := by
    simpa using (hasDerivAt_const x (ellipseHalfWidth + 1)).sub hx
  convert ((h₁.mul h₂).const_mul (4 * (ellipseHalfWidth - 1))) using 1
  · funext y
    change radiusCorrection y = 4 * (ellipseHalfWidth - 1) *
      ((4 - y ^ 2) * (ellipseHalfWidth + 1 - y))
    unfold radiusCorrection
    ring
  · ring

theorem intersectionPolynomial_hasDerivAt (x : ℝ) :
    HasDerivAt intersectionPolynomial (deriv intersectionPolynomial x) x :=
  ((unperturbedRadius_hasDerivAt x).sub (radiusCorrection_hasDerivAt x)).differentiableAt.hasDerivAt

theorem intersectionPolynomial_deriv_pos {x : ℝ} (hx : x ∈ Icc 1 2) :
    0 < deriv intersectionPolynomial x := by
  have hd := ((unperturbedRadius_hasDerivAt x).sub (radiusCorrection_hasDerivAt x)).deriv
  change deriv intersectionPolynomial x = _ at hd
  rw [hd, ← (unperturbedRadius_hasDerivAt x).deriv]
  have hx₀ : 0 ≤ x := zero_le_one.trans hx.1
  have h₁ : 0 ≤ 4 - x ^ 2 := by
    have h := pow_le_pow_left₀ hx₀ hx.2 2
    linarith
  have h₂ : 0 ≤ ellipseHalfWidth + 1 - x := by linarith [one_lt_ellipseHalfWidth, hx.2]
  have h₃ : 0 ≤ ellipseHalfWidth - 1 := sub_nonneg.mpr one_lt_ellipseHalfWidth.le
  have h₄ := unperturbedRadius_deriv_pos hx
  have h₅ : 0 ≤ 4 * (ellipseHalfWidth - 1) * (4 - x ^ 2 + 2 * x * (ellipseHalfWidth + 1 - x)) := by
    positivity
  linarith

private theorem radiusCorrection_antitone : AntitoneOn radiusCorrection (Icc 1 2) := by
  intro x hx y hy hxy
  unfold radiusCorrection
  have hx₀ : 0 ≤ x := zero_lt_one.le.trans hx.1
  have hy₀ : 0 ≤ y := zero_lt_one.le.trans hy.1
  have hn : 0 ≤ 4 - y ^ 2 := by
    have h : y ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr; exact hy.2
    linarith
  have hn' : 0 ≤ 4 - x ^ 2 := by
    have h : x ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr; exact hx.2
    linarith
  have hα : 0 ≤ ellipseHalfWidth - 1 := sub_nonneg.mpr one_lt_ellipseHalfWidth.le
  have hβ : 0 ≤ ellipseHalfWidth + 1 - y := by linarith [hy.2, one_lt_ellipseHalfWidth]
  gcongr

theorem intersectionPolynomial_strictMono : StrictMonoOn intersectionPolynomial (Icc 1 2) := by
  intro x hx y hy hxy
  have h₁ := unperturbedRadius_strictMono hx hy hxy
  have h₂ := radiusCorrection_antitone hx hy hxy.le
  unfold intersectionPolynomial
  linarith

theorem intersectionPolynomial_neg_of_le_one {l : ℝ} (hl : 0 ≤ l) (hle : l ≤ 1) :
    intersectionPolynomial l < 0 := by
  have h₁ : l ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
  have h₂ : l ^ 10 ≤ (1 : ℝ) ^ 10 := by gcongr
  simp only [one_pow] at h₁ h₂
  have hb : 1 ≤ 4 - 2 * l - l ^ 2 := by linarith
  have hb₂ : (1 : ℝ) ^ 2 ≤ (4 - 2 * l - l ^ 2) ^ 2 := by gcongr
  have hα : 0 < ellipseHalfWidth - 1 := sub_pos.mpr one_lt_ellipseHalfWidth
  have hβ : 0 < ellipseHalfWidth + 1 - l := by linarith [one_lt_ellipseHalfWidth]
  have hχ : 0 < 4 - l ^ 2 := by linarith
  have hcor : 0 < radiusCorrection l := by unfold radiusCorrection; positivity
  unfold intersectionPolynomial unperturbedRadius
  linarith

theorem intersectionPolynomial_two_pos : 0 < intersectionPolynomial 2 := by
  norm_num [intersectionPolynomial, unperturbedRadius, radiusCorrection]

theorem intersectionPolynomial_unique_root :
    ∃! l : ℝ, l ∈ Icc 0 2 ∧ intersectionPolynomial l = 0 := by
  have hc : Continuous intersectionPolynomial := by
    unfold intersectionPolynomial unperturbedRadius radiusCorrection
    fun_prop
  have himage := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num) hc.continuousOn
  have hmem : (0 : ℝ) ∈ Icc (intersectionPolynomial 1) (intersectionPolynomial 2) :=
    ⟨(intersectionPolynomial_neg_of_le_one zero_le_one le_rfl).le,
      intersectionPolynomial_two_pos.le⟩
  obtain ⟨l, hl, he⟩ := himage hmem
  refine ⟨l, ⟨⟨zero_lt_one.le.trans hl.1, hl.2⟩, he⟩, ?_⟩
  intro y hy
  have hy₁ : 1 < y := by
    by_contra! hn
    have h := intersectionPolynomial_neg_of_le_one hy.1.1 hn
    rw [hy.2] at h
    exact (lt_irrefl 0) h
  exact intersectionPolynomial_strictMono.injOn ⟨hy₁.le, hy.1.2⟩ hl (hy.2.trans he.symm)

theorem intersectionPolynomial_root_bounds {l : ℝ}
    (hl : l ∈ Icc 0 2) (h : intersectionPolynomial l = 0) : 1 < l ∧ l < 101 / 100 := by
  have h₁ : 1 < l := by
    by_contra! hle
    have hn := intersectionPolynomial_neg_of_le_one hl.1 hle
    linarith
  have h₂ : 0 < intersectionPolynomial (101 / 100) := by
    norm_num [intersectionPolynomial, unperturbedRadius, radiusCorrection, ellipseHalfWidth, outerRadius]
  refine ⟨h₁, ?_⟩
  by_contra! hle
  have hm := intersectionPolynomial_strictMono.monotoneOn
    (by norm_num : (101 / 100 : ℝ) ∈ Icc 1 2) ⟨h₁.le, hl.2⟩ hle
  linarith

theorem norm_circleA_at_radius {q : ℂ} (hq : ‖q‖ = outerRadius) :
    ‖circleA q‖ = 2 * (ellipseHalfWidth + q.re / outerRadius) := by
  have hq₀ : q ≠ 0 := by intro h; norm_num [h, outerRadius] at hq
  rw [circleA_eq_sq_div hq₀, norm_div, norm_pow, hq, Complex.sq_norm, Complex.normSq_add]
  rw [Complex.normSq_eq_norm_sq q, hq]
  norm_num [ellipseHalfWidth, outerRadius]
  ring

theorem re_circleA_at_radius {q : ℂ} {l : ℝ} (hq : ‖q‖ = outerRadius) (ha : ‖circleA q‖ = 2 * l) :
    (circleA q).re = 2 * ellipseHalfWidth * l + 2 - 2 * ellipseHalfWidth ^ 2 := by
  have h := norm_circleA_at_radius hq
  rw [ha] at h
  have hqr : q.re = outerRadius * (l - ellipseHalfWidth) :=
    ((div_eq_iff (by norm_num [outerRadius] : outerRadius ≠ 0)).1
      (show q.re / outerRadius = l - ellipseHalfWidth by linarith)).trans (mul_comm _ _)
  simp only [circleA, Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq, hq, hqr]
  norm_num [ellipseHalfWidth, outerRadius]
  ring

theorem normSq_sub_circleA (c : ℝ) (q : ℂ) :
    ‖(c : ℂ) - circleA q‖ ^ 2 = c ^ 2 + ‖circleA q‖ ^ 2 - 2 * c * (circleA q).re := by
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
  ring

theorem intersectionPolynomial_eq_norm_sub {q : ℂ} {l : ℝ}
    (hq : ‖q‖ = outerRadius) (ha : ‖circleA q‖ = 2 * l) :
    intersectionPolynomial l = l ^ 10 - ‖circleB q - ((l ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  have hb : circleB q = 4 - circleA q := eq_sub_of_add_eq' (circleA_add_circleB q)
  rw [hb, show (4 : ℂ) - circleA q - ((l ^ 2 : ℝ) : ℂ) =
    ((4 - l ^ 2 : ℝ) : ℂ) - circleA q by push_cast; ring,
    normSq_sub_circleA, ha, re_circleA_at_radius hq ha]
  unfold intersectionPolynomial unperturbedRadius radiusCorrection
  ring

theorem norm_unit_sub_one_sq {r : ℂ} (hr : ‖r‖ = 1) :
    ‖r - 1‖ ^ 2 = 2 - 2 * r.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq r, hr]
  norm_num

theorem unit_sub_one_sq_div {r : ℂ} (hr : ‖r‖ = 1) :
    (r - 1) ^ 2 / r = -((‖r - 1‖ ^ 2 : ℝ) : ℂ) := by
  have hr₀ : r ≠ 0 := by intro h; simp [h] at hr
  have hinv : r⁻¹ = starRingEnd ℂ r := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hr]
    norm_num
  calc
    _ = r + r⁻¹ - 2 := by field_simp; ring
    _ = _ := by
      rw [hinv, norm_unit_sub_one_sq hr]
      apply Complex.ext
      · simp [Complex.sub_re]
        ring
      · simp [Complex.sub_im]

theorem pairing_zero_coordinates {q r u v : ℂ} (hq : ‖q‖ = outerRadius)
    (hr : ‖r‖ = 1) (hu : ‖u‖ = 2) (hv : ‖v‖ = 2)
    (hF : (pairingData q r u v).F = 0) (hG : (pairingData q r u v).G = 0) :
    let l := ‖r - 1‖
    l ∈ Ioo 1 (101 / 100) ∧ intersectionPolynomial l = 0 ∧
      ‖circleA q‖ = 2 * l ∧
      u = circleA q / (r - 1) ∧
      v = -(circleA q * ((l ^ 4 : ℝ) : ℂ)) / (circleB q - ((l ^ 2 : ℝ) : ℂ)) := by
  dsimp only
  let l := ‖r - 1‖
  have hA₀ : circleA q ≠ 0 := circleA_ne_zero_of_norm_gt_one (by rw [hq]; exact one_lt_outerRadius)
  have hr₀ : r ≠ 0 := by intro h; simp [h] at hr
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
  have hF' : (r - 1) * u = circleA q := by
    have h : (r - 1) * u / circleA q = 1 := sub_eq_zero.mp hF
    simpa using (div_eq_iff hA₀).1 h
  have hr₁ : r - 1 ≠ 0 := by
    intro he
    exact hA₀ (by simpa [he] using hF'.symm)
  have hA : ‖circleA q‖ = 2 * l := by
    rw [← hF', norm_mul, hu]
    exact mul_comm _ _
  have hU : (pairingData q r u v).U = -((l ^ 2 : ℝ) : ℂ) := by
    change circleA q ^ 2 / (r * u ^ 2) = _
    rw [← hF', show ((r - 1) * u) ^ 2 / (r * u ^ 2) = (r - 1) ^ 2 / r by field_simp]
    exact unit_sub_one_sq_div hr
  have hG' : (circleB q - ((l ^ 2 : ℝ) : ℂ)) * v = -(circleA q * ((l ^ 4 : ℝ) : ℂ)) := by
    change circleA q * (pairingData q r u v).U ^ 2 +
      (circleB q + (pairingData q r u v).U) * v = 0 at hG
    rw [hU, neg_pow_two, ← Complex.ofReal_pow, ← pow_mul, ← sub_eq_add_neg] at hG
    linear_combination hG
  have hl : 0 < l := norm_pos_iff.mpr hr₁
  have hn : ‖circleB q - ((l ^ 2 : ℝ) : ℂ)‖ = l ^ 5 := by
    have h := congrArg norm hG'
    rw [norm_mul, hv, norm_neg, norm_mul, hA, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl.le _)] at h
    nlinarith only [h]
  have he : intersectionPolynomial l = 0 := by
    rw [intersectionPolynomial_eq_norm_sub hq hA, hn, ← pow_mul, sub_self]
  have hl₂ : l ≤ 2 := by
    have h := norm_sub_le r (1 : ℂ)
    norm_num [hr] at h
    exact h
  have hb := intersectionPolynomial_root_bounds ⟨hl.le, hl₂⟩ he
  have hB₀ : circleB q - ((l ^ 2 : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
  exact ⟨hb, he, hA, (eq_div_iff hr₁).2 (by rw [mul_comm, hF']),
    (eq_div_iff hB₀).2 (by rw [mul_comm]; exact hG')⟩

end Lean360
