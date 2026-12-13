import Lean360.AngularHomotopy
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory

namespace Lean360

noncomputable def deformationDenominator (z : ComplexCoordinates 5) (t : ℝ) : ℝ :=
  1 + t ^ 2 * (Complex.normSq (z 3) + Complex.normSq (z 4))

theorem deformationDenominator_pos (z : ComplexCoordinates 5) (t : ℝ) :
    0 < deformationDenominator z t := by
  unfold deformationDenominator
  have h := add_nonneg (Complex.normSq_nonneg (z 3)) (Complex.normSq_nonneg (z 4))
  positivity

noncomputable def deformQuadric (z : ComplexCoordinates 5) (t : ℝ) : ComplexCoordinates 5 :=
  let D := deformationDenominator z t
  ![z 0 / (Real.sqrt D : ℂ),
    (z 1 + (t : ℂ) ^ 2 * (starRingEnd ℂ) (z 3)) / (D : ℂ),
    (z 2 + (t : ℂ) ^ 2 * (starRingEnd ℂ) (z 4)) / (D : ℂ),
    z 3, z 4]

@[simp]
theorem deformQuadric_zero (z : ComplexCoordinates 5) : deformQuadric z 0 = z := by
  funext i
  fin_cases i <;> simp [deformQuadric, deformationDenominator]

theorem deformQuadric_preserves {z : ComplexCoordinates 5} (t : ℝ)
    (hz : quadricEquation z = 1) :
    quadricEquation (deformQuadric z t) = 1 := by
  set D := deformationDenominator z t
  have hD := deformationDenominator_pos z t
  have hn : (D : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hDsq : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hD)]
  have hDcast : (D : ℂ) = 1 + (t : ℂ) ^ 2 *
      (z 3 * (starRingEnd ℂ) (z 3) + z 4 * (starRingEnd ℂ) (z 4)) := by
    simp [D, deformationDenominator, Complex.mul_conj]
  simp only [quadricEquation, deformQuadric]
  change (z 0 / (Real.sqrt D : ℂ)) ^ 2 +
      z 3 * ((z 1 + (t : ℂ) ^ 2 * (starRingEnd ℂ) (z 3)) / (D : ℂ)) +
      z 4 * ((z 2 + (t : ℂ) ^ 2 * (starRingEnd ℂ) (z 4)) / (D : ℂ)) = 1
  rw [div_pow, hDsq]
  field_simp
  unfold quadricEquation at hz
  linear_combination hz - hDcast

private theorem contDiff_normSq {m : WithTop ℕ∞} : ContDiff ℝ m Complex.normSq := by
  change ContDiff ℝ m (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem contDiff_deformQuadric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {z : E → ComplexCoordinates 5} {t : E → ℝ}
    (hz : ContDiff ℝ m z) (ht : ContDiff ℝ m t) :
    ContDiff ℝ m (fun x => deformQuadric (z x) (t x)) := by
  let D := fun x => deformationDenominator (z x) (t x)
  have hcoord (i : Fin 5) : ContDiff ℝ m (fun x => z x i) := contDiff_pi.mp hz i
  have hD : ContDiff ℝ m D := by
    unfold D deformationDenominator
    exact contDiff_const.add ((ht.pow 2).mul
      ((contDiff_normSq.comp (hcoord 3)).add (contDiff_normSq.comp (hcoord 4))))
  have hDs : ContDiff ℝ m (fun x => Real.sqrt (D x)) :=
    hD.sqrt (fun x => (deformationDenominator_pos (z x) (t x)).ne')
  have hDinv := hD.inv (fun x => (deformationDenominator_pos (z x) (t x)).ne')
  have hDsinv := hDs.inv (fun x => (Real.sqrt_pos.2 (deformationDenominator_pos (z x) (t x))).ne')
  have hInv := Complex.ofRealCLM.contDiff.comp hDinv
  have hInvSqrt := Complex.ofRealCLM.contDiff.comp hDsinv
  have htc : ContDiff ℝ m (fun x => (t x : ℂ)) := Complex.ofRealCLM.contDiff.comp ht
  have hc (i : Fin 5) : ContDiff ℝ m (fun x => (starRingEnd ℂ) (z x i)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hcoord i)
  refine contDiff_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [deformQuadric, D, div_eq_mul_inv] using (hcoord 0).mul hInvSqrt
  · simpa [deformQuadric, D, div_eq_mul_inv] using
      ((hcoord 1).add ((htc.pow 2).mul (hc 3))).mul hInv
  · simpa [deformQuadric, D, div_eq_mul_inv] using
      ((hcoord 2).add ((htc.pow 2).mul (hc 4))).mul hInv
  · exact hcoord 3
  · exact hcoord 4

set_option maxRecDepth 4096 in
theorem quadric_deformation_invariance (z : Angles → ComplexCoordinates 5)
    (hz : ContDiff ℝ 2 z) (hQ : ∀ θ, quadricEquation (z θ) = 1)
    (hPeriodic : ∀ i θ, z (θ + (2 * Real.pi) • coordinateVector i) = z θ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ θ in angularBox, quadricPullback (fun x => deformQuadric (z x) t) θ coordinateVector) =
      ∫ θ in angularBox, quadricPullback z θ coordinateVector := by
  let H (x : Coordinates 5) := deformQuadric (z (Fin.tail x)) (x 0)
  have htail : ContDiff ℝ 2 (Fin.tail : Coordinates 5 → Coordinates 4) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  have hH : ContDiff ℝ 2 H := contDiff_deformQuadric (hz.comp htail) (contDiff_apply ℝ ℝ 0)
  have hHQ (x) : quadricEquation (H x) = 1 := deformQuadric_preserves (x 0) (hQ (Fin.tail x))
  have hp (i : Fin 4) (x : Coordinates 5) :
      H (x + (2 * Real.pi) • coordinateVector i.succ) = H x := by
    have hs : Fin.tail (x + (2 * Real.pi) • coordinateVector i.succ) =
        Fin.tail x + (2 * Real.pi) • coordinateVector i := by
      funext j
      simp [Fin.tail_def, coordinateVector, Pi.single_apply, Fin.succ_inj]
    have hzero : (x + (2 * Real.pi) • coordinateVector i.succ) 0 = x 0 := by
      simp [coordinateVector]
    simp only [H, hs, hzero, hPeriodic]
  have h := angular_quadric_homotopy H hH hHQ hp ht
  change (∫ θ in angularBox, quadricPullback (fun x => deformQuadric (z x) t) θ coordinateVector) =
    ∫ θ in angularBox, quadricPullback (fun x => deformQuadric (z x) 0) θ coordinateVector at h
  exact h.trans (congrArg
    (fun f : Angles → ComplexCoordinates 5 => ∫ θ in angularBox, quadricPullback f θ coordinateVector)
    (funext (fun x => deformQuadric_zero (z x))))

end Lean360
