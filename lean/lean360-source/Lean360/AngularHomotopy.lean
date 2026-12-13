import Lean360.QuadricForms
import Lean360.FourAngles

open MeasureTheory Set

namespace Lean360

private noncomputable def angleEmbedding : Coordinates 4 →L[ℝ] Coordinates 5 :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun i => ContinuousLinearMap.proj i))

private theorem angleEmbedding_apply (x : Coordinates 4) :
    angleEmbedding x = Fin.cons 0 x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem angleEmbedding_coordinate (i : Fin 4) :
    angleEmbedding (coordinateVector i) = coordinateVector i.succ := by
  rw [angleEmbedding_apply]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [coordinateVector]
  · by_cases hk : k = i
    · subst k
      simp [coordinateVector]
    · simp [coordinateVector, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (Fin.succ_injective _ |>.ne hk)]

private theorem hasFDerivAt_angleInsert (t : ℝ) (θ : Coordinates 4) :
    HasFDerivAt (fun y : Coordinates 4 => Fin.cons t y) angleEmbedding θ := by
  have h : (fun y : Coordinates 4 => Fin.cons t y) =
      fun y => Pi.single (0 : Fin 5) t + angleEmbedding y := by
    funext y i
    rw [angleEmbedding_apply]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h]
  exact angleEmbedding.hasFDerivAt.const_add _

private theorem quadricPullback_period {H : Coordinates 5 → ComplexCoordinates 5}
    (hH : Differentiable ℝ H) (c : Coordinates 5) (hc : ∀ x, H (x + c) = H x)
    (x : Coordinates 5) : quadricPullback H (x + c) = quadricPullback H x := by
  have h := ((hH (x + c)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const c)).fderiv
  have hdiff : fderiv ℝ H (x + c) = fderiv ℝ H x := by
    simpa only [Function.comp_def, id_eq, hc, ContinuousLinearMap.comp_id] using h.symm
  simp only [quadricPullback, hc, hdiff]

private theorem faceForm_zero_eq_slice (H : Coordinates 5 → ComplexCoordinates 5)
    (hH : Differentiable ℝ H) (t : ℝ) (θ : Coordinates 4) :
    faceForm (quadricPullback H) 0 (Fin.cons t θ) =
      quadricPullback (fun x => H (Fin.cons t x)) θ coordinateVector := by
  have hd := ((hH (Fin.cons t θ)).hasFDerivAt.comp θ (hasFDerivAt_angleInsert t θ)).fderiv
  have hde :
      fderiv ℝ (fun x => H (Fin.cons t x)) θ =
        fderiv ℝ H (Fin.cons t θ) ∘L angleEmbedding := hd
  simp only [faceForm, Fin.val_zero, pow_zero, one_zsmul, quadricPullback, hde,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.comp_apply, angleEmbedding_coordinate, Fin.removeNth_zero,
    Fin.tail_def]

def closedAngularBox : Set Angles := Icc (fun _ => 0) (fun _ => 2 * Real.pi)

theorem angularBox_ae_eq_closed : angularBox =ᵐ[volume] closedAngularBox := by
  rw [volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc

theorem angular_quadric_homotopy
    (H : Coordinates 5 → ComplexCoordinates 5) (hH : ContDiff ℝ 2 H)
    (hQ : ∀ x, quadricEquation (H x) = 1)
    (hPeriod : ∀ (i : Fin 4) x, H (x + (2 * Real.pi) • coordinateVector i.succ) = H x)
    {s t : ℝ} (hst : s ≤ t) :
    (∫ θ in angularBox, quadricPullback (fun x => H (Fin.cons t x)) θ coordinateVector) =
      ∫ θ in angularBox, quadricPullback (fun x => H (Fin.cons s x)) θ coordinateVector := by
  let lo : Coordinates 5 := Fin.cons s (fun _ => 0)
  let hi : Coordinates 5 := Fin.cons t (fun _ => 2 * Real.pi)
  let ω := quadricPullback H
  have hab : lo ≤ hi := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hst
    · change 0 ≤ 2 * Real.pi
      positivity
  have hdiff : Differentiable ℝ H := hH.differentiable (by decide)
  have hω : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ ω x :=
    fun x _ => differentiableAt_quadricPullback (hH.contDiffAt (x := x))
  have hclosed (x : Coordinates 5) : extDeriv ω x = 0 :=
    extDeriv_quadricPullback_eq_zero H x hH.contDiffAt hQ
  have hInt : IntegrableOn (fun x => extDeriv ω x coordinateVector) (Icc lo hi) := by
    simp [hclosed]
  have hbox := integral_extDeriv_box hab ω hω hInt
  have hside (j : Fin 4) (y : Coordinates 4) :
      faceForm ω j.succ (j.succ.insertNth (hi j.succ) y) =
        faceForm ω j.succ (j.succ.insertNth (lo j.succ) y) := by
    have hp :
        j.succ.insertNth (hi j.succ) y = j.succ.insertNth (lo j.succ) y +
          (2 * Real.pi) • coordinateVector j.succ := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply]
      by_cases h : i = j.succ
      · subst i
        simp [lo, hi, coordinateVector]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
        simp [coordinateVector]
    rw [hp]
    simp only [faceForm, ω]
    rw [quadricPullback_period hdiff _ (hPeriod j)]
  simp only [hclosed, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, integral_zero,
    Fin.sum_univ_succ, hside, sub_self, Finset.sum_const_zero, add_zero] at hbox
  rw [setIntegral_congr_set angularBox_ae_eq_closed, setIntegral_congr_set angularBox_ae_eq_closed]
  apply sub_eq_zero.mp
  simpa [lo, hi, ω, Function.comp_def, closedAngularBox, Fin.insertNth_zero',
    faceForm_zero_eq_slice H hdiff] using
    hbox.symm

end Lean360
