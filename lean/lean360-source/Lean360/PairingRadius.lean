import Lean360.FourAngles
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

namespace Lean360

noncomputable def outerRadius : ℝ := 101 / 100

theorem one_lt_outerRadius : 1 < outerRadius := by norm_num [outerRadius]

theorem norm_anglePoint (ρ : ℝ) (θ : Angles) (i : Fin 4) :
    ‖anglePoint ρ θ i‖ = |![ρ, 1, 2, 2] i| := by
  have h : anglePoint ρ θ i = circleMap 0 (![ρ, 1, 2, 2] i) (θ i) := by
    simp [anglePoint, circleMap, mul_comm Complex.I]
  rw [h, norm_circleMap_zero]

theorem norm_anglePoint_outer (θ : Angles) : ‖anglePoint outerRadius θ 0‖ = outerRadius := by
  rw [norm_anglePoint]
  norm_num [outerRadius]

theorem norm_anglePoint_one (ρ : ℝ) (θ : Angles) : ‖anglePoint ρ θ 1‖ = 1 := by
  simp [norm_anglePoint]

theorem norm_anglePoint_two (ρ : ℝ) (θ : Angles) : ‖anglePoint ρ θ 2‖ = 2 := by
  simp [norm_anglePoint]

theorem norm_anglePoint_three (ρ : ℝ) (θ : Angles) : ‖anglePoint ρ θ 3‖ = 2 := by
  simp [norm_anglePoint]

noncomputable def circleC (q : ℂ) : ℂ := circleA q * circleB q

theorem circleA_eq_sq_div {q : ℂ} (hq : q ≠ 0) : circleA q = (q + 1) ^ 2 / q := by
  unfold circleA
  field_simp
  ring

theorem circleC_eq {q : ℂ} (hq : q ≠ 0) : circleC q = 2 - q ^ 2 - (q⁻¹) ^ 2 := by
  unfold circleC circleA circleB
  field_simp
  ring

theorem circleA_ne_zero_of_norm_gt_one {q : ℂ} (hq : 1 < ‖q‖) : circleA q ≠ 0 := by
  have hq₀ : q ≠ 0 := by intro h; norm_num [h] at hq
  rw [circleA_eq_sq_div hq₀]
  refine div_ne_zero (pow_ne_zero _ ?_) hq₀
  intro h
  have hq' : q = -1 := eq_neg_of_add_eq_zero_left h
  simp [hq'] at hq

theorem norm_circleC_lt {q : ℂ} (hq : ‖q‖ = outerRadius) : ‖circleC q‖ < 41 / 10 := by
  have hq₀ : q ≠ 0 := by
    intro h
    norm_num [h, outerRadius] at hq
  rw [circleC_eq hq₀]
  calc
    _ ≤ ‖(2 : ℂ) - q ^ 2‖ + ‖(q⁻¹) ^ 2‖ := norm_sub_le _ _
    _ ≤ ‖(2 : ℂ)‖ + ‖q ^ 2‖ + ‖(q⁻¹) ^ 2‖ := by gcongr; exact norm_sub_le _ _
    _ < _ := by simp only [norm_pow, norm_inv, hq]; norm_num [outerRadius]

noncomputable def firstInner (r u : ℂ) : ℂ := r ^ 2 * u

noncomputable def secondInner (r u : ℂ) : ℂ := -u / r

theorem pairingT_eq_sub (q r u v : ℂ) (ha : circleA q ≠ 0) (hr : r ≠ 0) :
    (pairingData q r u v).T = 12 - firstInner r u - secondInner r u - v := by
  unfold pairingData PairingData.T firstInner secondInner
  dsimp
  field_simp
  ring

theorem norm_firstInner (r u : ℂ) (hr : ‖r‖ = 1) (hu : ‖u‖ = 2) :
    ‖firstInner r u‖ = 2 := by simp [firstInner, norm_pow, hr, hu]

theorem norm_secondInner (r u : ℂ) (hr : ‖r‖ = 1) (hu : ‖u‖ = 2) :
    ‖secondInner r u‖ = 2 := by simp [secondInner, hr, hu]

theorem norm_T_ge {a b v : ℂ} (ha : ‖a‖ = 2) (hb : ‖b‖ = 2) (hv : ‖v‖ = 2) :
    6 ≤ ‖12 - a - b - v‖ := by
  have h := norm_add_le (12 - a - b - v) (a + b + v)
  have h12 : (12 - a - b - v) + (a + b + v) = (12 : ℂ) := by ring
  have hab := norm_add_le a b
  have habv := norm_add_le (a + b) v
  rw [h12] at h
  norm_num at h
  linarith

theorem norm_innerCorrection_lt_half {c a b v : ℂ}
    (hc : ‖c‖ < 41 / 10) (ha : ‖a‖ = 2) (hb : ‖b‖ = 2) (hv : ‖v‖ = 2) :
    ‖4 * c ^ 2 / (a * b * v * (12 - a - b - v) ^ 2)‖ < 1 / 2 := by
  have hT := norm_T_ge ha hb hv
  simp only [norm_div, norm_mul, norm_pow, ha, hb, hv]
  norm_num
  rw [div_lt_iff₀ (by positivity)]
  have hc' : ‖c‖ ^ 2 ≤ (41 / 10 : ℝ) ^ 2 := by gcongr
  have hT' : (6 : ℝ) ^ 2 ≤ ‖12 - a - b - v‖ ^ 2 := by gcongr
  linarith

theorem pairingCorrection_eq (q r u v : ℂ) (hr : r ≠ 0) (hu : u ≠ 0) :
    4 * (pairingData q r u v).B ^ 2 * (pairingData q r u v).U /
        (v * (pairingData q r u v).T ^ 2) =
      -(4 * circleC q ^ 2 /
        (firstInner r u * secondInner r u * v * (pairingData q r u v).T ^ 2)) := by
  let p := pairingData q r u v
  change (4 * p.B ^ 2 * p.U) / (v * p.T ^ 2) =
    -(4 * circleC q ^ 2 / (firstInner r u * secondInner r u * v * p.T ^ 2))
  have hab : firstInner r u * secondInner r u = -(r * u ^ 2) := by
    unfold firstInner secondInner
    field_simp
  rw [hab]
  simp only [p, pairingData, circleC, mul_pow, neg_mul, div_neg, neg_neg]
  rw [← div_div]
  ring

theorem norm_angleData_correction_lt_half (θ : Angles) :
    let p := angleData outerRadius θ
    ‖4 * p.B ^ 2 * p.U / (p.v * p.T ^ 2)‖ < 1 / 2 := by
  let q := anglePoint outerRadius θ 0
  let r := anglePoint outerRadius θ 1
  let u := anglePoint outerRadius θ 2
  let v := anglePoint outerRadius θ 3
  have hq := norm_anglePoint_outer θ
  have hr := norm_anglePoint_one outerRadius θ
  have hu := norm_anglePoint_two outerRadius θ
  have hv := norm_anglePoint_three outerRadius θ
  have hr₀ : r ≠ 0 := by
    intro h
    change ‖r‖ = 1 at hr
    simp [h] at hr
  have hu₀ : u ≠ 0 := by
    intro h
    change ‖u‖ = 2 at hu
    simp [h] at hu
  have ha₀ := circleA_ne_zero_of_norm_gt_one (by rw [hq]; exact one_lt_outerRadius)
  change ‖4 * (pairingData q r u v).B ^ 2 * (pairingData q r u v).U /
    (v * (pairingData q r u v).T ^ 2)‖ < 1 / 2
  rw [pairingCorrection_eq q r u v hr₀ hu₀, norm_neg, pairingT_eq_sub q r u v ha₀ hr₀]
  exact norm_innerCorrection_lt_half (norm_circleC_lt hq)
    (norm_firstInner r u hr hu) (norm_secondInner r u hr hu) hv

end Lean360
