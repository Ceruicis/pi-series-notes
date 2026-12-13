import Lean360.AngularIntegration
import Lean360.LaurentDeterminant
import Lean360.PairingRotations
import Lean360.ProjectedAverage

open MeasureTheory Set Filter
open scoped BigOperators

namespace Lean360

private noncomputable def pairingIntegrand (x : Angles) : ℂ :=
  angularDeterminant (angleFunctions outerRadius) x / (angleFunctions outerRadius).Y x ^ 5

private theorem continuous_pairingIntegrand : Continuous pairingIntegrand := by
  have he (x : Angles) : pairingIntegrand x = (weightedJacobian normalizedPairing x).det :=
    (pairingIntegrand_eq_normalized x).trans (quadricPullback_coordinate_eval _ _)
  rw [show pairingIntegrand = fun x => (weightedJacobian normalizedPairing x).det from funext he]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_const.mul ((continuous_apply j).comp smooth_normalizedPairing.continuous)
  · exact (continuous_apply j).comp
      ((smooth_normalizedPairing.continuous_fderiv (by decide)).clm_apply continuous_const)

private theorem pairingIntegrand_period (i : Fin 4) (x : Angles) :
    pairingIntegrand (x + (2 * Real.pi) • coordinateVector i) = pairingIntegrand x := by
  let shift : Angles := (2 * Real.pi) • coordinateVector i
  have hp : (fun y => normalizedPairing (y + shift)) = normalizedPairing :=
    funext (normalizedPairing_period i)
  have hd : fderiv ℝ normalizedPairing (x + shift) = fderiv ℝ normalizedPairing x := by
    rw [← fderiv_comp_add_right, hp]
  unfold pairingIntegrand
  rw [pairingIntegrand_eq_normalized, pairingIntegrand_eq_normalized,
    quadricPullback_coordinate_eval, quadricPullback_coordinate_eval]
  simp only [weightedJacobian, normalizedPairing_period, show
    fderiv ℝ normalizedPairing (x + (2 * Real.pi) • coordinateVector i) =
      fderiv ℝ normalizedPairing x from hd]

private noncomputable def shiftedMean (x : Angles) : ℂ :=
  ((∑ i : Fin 3, pairingIntegrand (x + pairingShift false i)) / 3 +
    (∑ i : Fin 3, pairingIntegrand (x + pairingShift true i)) / 3) / 2

private theorem continuous_shiftedMean : Continuous shiftedMean :=
  (((continuous_finset_sum _ fun _ _ =>
    continuous_pairingIntegrand.comp (continuous_id.add continuous_const)).div_const 3).add
    ((continuous_finset_sum _ fun _ _ =>
      continuous_pairingIntegrand.comp (continuous_id.add continuous_const)).div_const 3)).div_const 2

private theorem integral_shiftedMean :
    (∫ x in angularBox, shiftedMean x) = ∫ x in angularBox, pairingIntegrand x := by
  let f (swap : Bool) (i : Fin 3) (x : Angles) := pairingIntegrand (x + pairingShift swap i)
  have hf (swap : Bool) (i : Fin 3) : IntegrableOn (f swap i) angularBox :=
    integrableOn_angularBox (continuous_pairingIntegrand.comp (continuous_id.add continuous_const))
  have divide (c : ℂ) (g : Angles → ℂ) :
      (∫ x in angularBox, g x / c) = (∫ x in angularBox, g x) / c :=
    integral_div (μ := volume.restrict angularBox) c g
  have hI (swap : Bool) :
      (∫ x in angularBox, (∑ i : Fin 3, f swap i x) / 3) = ∫ x in angularBox, pairingIntegrand x := by
    rw [divide 3 (fun x => ∑ i : Fin 3, f swap i x),
      integral_finset_sum _ (fun i _ => hf swap i)]
    have ht (i : Fin 3) : (∫ x in angularBox, f swap i x) = ∫ x in angularBox, pairingIntegrand x :=
      integral_angularBox_translate _ continuous_pairingIntegrand pairingIntegrand_period (pairingShift swap i)
    simp_rw [ht]
    simp
  have hi (swap : Bool) : IntegrableOn (fun x => (∑ i : Fin 3, f swap i x) / 3) angularBox :=
    integrableOn_angularBox ((continuous_finset_sum _ fun i _ =>
      continuous_pairingIntegrand.comp (continuous_id.add continuous_const)).div_const 3)
  change (∫ x in angularBox, ((∑ i : Fin 3, f false i x) / 3 + (∑ i : Fin 3, f true i x) / 3) / 2) = _
  rw [divide 2 (fun x =>
      (∑ i : Fin 3, f false i x) / 3 + (∑ i : Fin 3, f true i x) / 3),
    integral_add (hi false) (hi true), hI false, hI true]
  ring

private noncomputable def projectedIntegrand (x : Angles) : ℂ :=
  let q := anglePoint outerRadius x 0
  let r := anglePoint outerRadius x 1
  let u := anglePoint outerRadius x 2
  let v := anglePoint outerRadius x 3
  Certificate.projectedValue (firstInner r u * secondInner r u) v
    (firstInner r u + secondInner r u) (circleC q) / (angleFunctions outerRadius).Y x ^ 5

private theorem pairingIntegrand_shift (x : Angles) (hx : anglePoint outerRadius x 1 ^ (6 : ℕ) ≠ 1)
    (swap : Bool) (i : Fin 3) :
    let q := outerTurn swap (anglePoint outerRadius x 0)
    let r := anglePoint outerRadius x 1
    let u := anglePoint outerRadius x 2
    let v := anglePoint outerRadius x 3
    let z := cubicRoot ^ i.val
    let A := circleA q
    pairingIntegrand (x + pairingShift swap i) =
      Certificate.determinantValue A (circleB q) (A ^ 2 / (r * u ^ 2))
        ((r * z - 1) * (u * z) / A) v / (angleFunctions outerRadius).Y x ^ 5 := by
  dsimp only
  let y := x + pairingShift swap i
  let r := anglePoint outerRadius x 1
  let u := anglePoint outerRadius x 2
  let z := cubicRoot ^ i.val
  obtain ⟨hq, hr, hu, hv⟩ := anglePoint_pairingShift x swap i
  have hz : z ^ (3 : ℕ) = 1 := cubicRoot_pow_cubed i.val
  have hru : (r * z) * (u * z) ^ 2 = r * u ^ 2 := by
    linear_combination r * u ^ 2 * hz
  have hy := angle_r_regular y (angle_r_regular_shift x hx swap i)
  have hd : reciprocalSlope y ≠ 0 :=
    div_ne_zero (mul_ne_zero hy.2.1 (angle_nonzero y 2)) (angle_A_ne_zero y)
  unfold pairingIntegrand
  rw [angularDeterminant_eq_laurent y hy.1 hd, angleY_pairingShift]
  simp only [angleData, pairingData]
  rw [hq, hr, hu, hv, hru]

set_option maxRecDepth 4096 in
private theorem shiftedMean_eq_projected (x : Angles)
    (hx : anglePoint outerRadius x 1 ^ (6 : ℕ) ≠ 1) :
    shiftedMean x = projectedIntegrand x := by
  let q := anglePoint outerRadius x 0
  let r := anglePoint outerRadius x 1
  let u := anglePoint outerRadius x 2
  let v := anglePoint outerRadius x 3
  let A := circleA q
  let B := circleB q
  let Y := (angleFunctions outerRadius).Y x
  have hr : r ≠ 0 := angle_nonzero x 1
  have hU : u ≠ 0 := angle_nonzero x 2
  have hs : r ^ 2 * u - u / r ≠ 0 := (angle_r_regular x hx).2.2
  have hA : A ≠ 0 := angle_A_ne_zero x
  have hB : B ≠ 0 := angle_B_ne_zero x
  have he := Certificate.projectedValue_eq (v := v) hA hB (circleA_add_circleB q)
    hr hU cubicRoot_quadratic hs
  unfold shiftedMean projectedIntegrand
  simp_rw [pairingIntegrand_shift x hx]
  change _ = Certificate.projectedValue (firstInner r u * secondInner r u) v
    (firstInner r u + secondInner r u) (A * B) / Y ^ 5
  rw [firstInner_mul_secondInner hr, firstInner_add_secondInner, he]
  simp only [show ∀ q : ℂ, outerTurn false q = q from fun _ => rfl,
    circleA_outerTurn_true, circleB_outerTurn_true]
  let V (a b : ℂ) (i : Fin 3) := Certificate.determinantValue a b (a ^ 2 / (r * u ^ 2))
    ((r * cubicRoot ^ i.val - 1) * (u * cubicRoot ^ i.val) / a) v
  change ((∑ i, V A B i / Y ^ 5) / 3 + (∑ i, V B A i / Y ^ 5) / 3) / 2 =
    ((∑ i, V A B i) / 3 + (∑ i, V B A i) / 3) / 2 / Y ^ 5
  have hsum (a b : ℂ) : (∑ i, V a b i / Y ^ 5) = (∑ i, V a b i) / Y ^ 5 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum A B, hsum B A]
  generalize (∑ i, V A B i) = s₁
  generalize (∑ i, V B A i) = s₂
  ring

private theorem projectedIntegrand_cons (β : ℝ) (x : InnerAngles) :
    projectedIntegrand (Fin.cons β x) =
      (Certificate.projectedTerms.map (fun t => projectedMonomialIntegrand β t x)).sum := by
  have hq : anglePoint outerRadius (Fin.cons β x) 0 = circleMap 0 outerRadius β := by
    simp [anglePoint, circleMap_zero, mul_comm Complex.I]
  have hr : anglePoint outerRadius (Fin.cons β x) 1 = innerPoint x 0 := by
    simp [anglePoint, innerPoint, circleMap_zero, mul_comm Complex.I]
  have h₂ : (Fin.cons β x : Angles) 2 = x 1 := @Fin.cons_succ 3 (fun _ => ℝ) β x (1 : Fin 3)
  have h₃ : (Fin.cons β x : Angles) 3 = x 2 := @Fin.cons_succ 3 (fun _ => ℝ) β x (2 : Fin 3)
  have hu : anglePoint outerRadius (Fin.cons β x) 2 = innerPoint x 1 := by
    simp [anglePoint, innerPoint, circleMap_zero, mul_comm Complex.I, h₂]
  have hv : anglePoint outerRadius (Fin.cons β x) 3 = innerV x := by
    simp [anglePoint, innerV, innerPoint, circleMap_zero, mul_comm Complex.I, h₃]
  unfold projectedIntegrand
  dsimp only
  rw [hq, hr, hu, hv]
  let Y := (angleFunctions outerRadius).Y (Fin.cons β x)
  let b := innerA x * innerB x
  let s := innerA x + innerB x
  let C := outerC β
  change ((Certificate.projectedTerms.map (fun t =>
    (t.2 : ℂ) * (b ^ t.1.1 * innerV x ^ t.1.2.1 * s ^ t.1.2.2.1 * C ^ t.1.2.2.2))).sum) / Y ^ 5 = _
  have hsum (ts : List ProjectedTerm) (ht : ∀ t ∈ ts, 0 ≤ t.1.2.2.1) :
      ((ts.map (fun t =>
        (t.2 : ℂ) * (b ^ t.1.1 * innerV x ^ t.1.2.1 * s ^ t.1.2.2.1 * C ^ t.1.2.2.2))).sum) /
        Y ^ 5 = (ts.map (fun t => projectedMonomialIntegrand β t x)).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons, List.sum_cons, add_div, ih (fun a ha => ht a (List.mem_cons_of_mem _ ha)),
        List.map_cons, List.sum_cons]
      congr 1
      have hk := ht t List.mem_cons_self
      rcases t with ⟨⟨l,j,k,p⟩,c⟩
      change 0 ≤ k at hk
      change (c : ℂ) * (b ^ l * innerV x ^ j * s ^ k * C ^ p) / Y ^ 5 =
        (c : ℂ) * C ^ p * (b ^ l * innerV x ^ j * s ^ k.toNat / Y ^ 5)
      rw [← zpow_natCast s k.toNat, Int.toNat_of_nonneg hk]
      ring
  exact hsum _ (fun t ht => (Certificate.projected_support.2 t ht).2.2.2.2.1)

theorem angularAverage_eq_projected : angularAverage (angleFunctions outerRadius) = projectedAngularAverage := by
  unfold angularAverage
  change (∫ x in angularBox, pairingIntegrand x) / (2 * Real.pi : ℂ) ^ 4 = _
  rw [← integral_shiftedMean]
  have he : shiftedMean =ᵐ[volume.restrict angularBox] projectedIntegrand :=
    ae_anglePoint_one_pow_six_ne_one.mono shiftedMean_eq_projected
  have hI := (integrableOn_angularBox continuous_shiftedMean).congr he
  rw [integral_congr_ae he, integral_angularBox_iterated hI]
  simp_rw [projectedIntegrand_cons]
  unfold projectedAngularAverage
  let f (β : ℝ) := ∫ x in innerBox,
    (Certificate.projectedTerms.map (fun t => projectedMonomialIntegrand β t x)).sum
  let Z := (2 * Real.pi : ℂ)
  change (∫ β in Ioc (0 : ℝ) (2 * Real.pi), f β) / Z ^ 4 =
    (∫ β in Ioc (0 : ℝ) (2 * Real.pi), f β / Z ^ 3) / Z
  have hdiv : (∫ β in Ioc (0 : ℝ) (2 * Real.pi), f β / Z ^ 3) =
      (∫ β in Ioc (0 : ℝ) (2 * Real.pi), f β) / Z ^ 3 :=
    integral_div (μ := volume.restrict (Ioc 0 (2 * Real.pi))) (Z ^ 3) f
  rw [hdiv, div_div, ← pow_succ]

theorem pairing_angularAverage_eq_tsum :
    angularAverage (angleFunctions outerRadius) =
      (((∑' n : ℕ, term n) : ℝ) : ℂ) / 270 := by
  rw [angularAverage_eq_projected, projectedAngularAverage_eq, outerAverage_eq_tsum]

end Lean360
