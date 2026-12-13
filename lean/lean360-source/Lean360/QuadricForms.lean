import Lean360.BoxStokes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fin.VecNotation

open ContinuousAlternatingMap

namespace Lean360

abbrev ComplexCoordinates (n : ℕ) := Fin n → ℂ

noncomputable def determinantForm (n : ℕ) :
    ComplexCoordinates n [⋀^Fin n]→L[ℝ] ℂ := by
  let f : ComplexCoordinates n [⋀^Fin n]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  exact {
    toFun := f
    map_update_add' := fun v i x y => f.map_update_add v i x y
    map_update_smul' := by
      intro _ v i c x
      have hx : (c • x : ComplexCoordinates n) = ((c : ℂ) • x) := by
        funext j
        exact (algebraMap_smul ℝ c (x j)).symm
      calc
        _ = f (Function.update v i ((c : ℂ) • x)) :=
          congrArg (fun y => f (Function.update v i y)) hx
        _ = (c : ℂ) • f (Function.update v i x) := f.map_update_smul v i (c : ℂ) x
        _ = _ := algebraMap_smul ℝ c _
    map_eq_zero_of_eq' := fun v i j h hne => f.map_eq_zero_of_eq v h hne
    cont := continuous_id.matrix_det
  }

@[simp]
theorem determinantForm_apply {n : ℕ} (v : Fin n → ComplexCoordinates n) :
    determinantForm n v = (Matrix.of v).det := rfl

private noncomputable def scaleCoordinates {n : ℕ} (w : ComplexCoordinates n) :
    ComplexCoordinates n →L[ℝ] ComplexCoordinates n :=
  ContinuousLinearMap.pi fun j =>
    ((ContinuousLinearMap.mul ℂ ℂ (w j)).restrictScalars ℝ) ∘L ContinuousLinearMap.proj j

noncomputable def weightedDeterminantForm {n : ℕ} (w : ComplexCoordinates (n + 1)) :
    ComplexCoordinates (n + 1) →L[ℝ]
      (ComplexCoordinates (n + 1) [⋀^Fin n]→L[ℝ] ℂ) :=
  (determinantForm (n + 1)).curryLeft ∘L scaleCoordinates w

@[simp]
theorem weightedDeterminantForm_apply {n : ℕ} (w z : ComplexCoordinates (n + 1))
    (v : Fin n → ComplexCoordinates (n + 1)) :
    weightedDeterminantForm w z v =
      (Matrix.of (Fin.cons (fun j => w j * z j) v)).det := by
  simp [weightedDeterminantForm, scaleCoordinates, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1

theorem extDeriv_weightedDeterminantForm {n : ℕ} (w z : ComplexCoordinates (n + 1))
    (v : Fin (n + 1) → ComplexCoordinates (n + 1)) :
    extDeriv (weightedDeterminantForm w) z v = (∑ j, w j) * (Matrix.of v).det := by
  rw [extDeriv_apply (weightedDeterminantForm w).differentiableAt]
  let A := Matrix.of v
  calc
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        w j * ((-1 : ℂ) ^ (i.val + j.val) * A i j *
          (A.submatrix i.succAbove j.succAbove).det) := by
      apply Finset.sum_congr rfl
      intro i _
      have hd :=
        ((weightedDeterminantForm w).hasFDerivAt.continuousAlternatingMap_apply_const
          (i.removeNth v) (x := z)).fderiv
      rw [hd, ContinuousLinearMap.flipAlternating_apply_apply, weightedDeterminantForm_apply,
        Matrix.det_succ_row_zero, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hminor :
          (Matrix.of (Fin.cons (fun j => w j * v i j) (i.removeNth v))).submatrix
            Fin.succ j.succAbove = A.submatrix i.succAbove j.succAbove := by
        ext a b
        rfl
      rw [hminor]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add,
        Matrix.of_apply, Fin.cons_zero]
      change _ = w j * ((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val * v i j * _)
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Matrix.det_succ_column]
      rw [Finset.sum_mul]

abbrev quadricWeights : ComplexCoordinates 5 := ![1, 2, 2, 0, 0]

noncomputable def quadricForm :
    ComplexCoordinates 5 →L[ℝ] (ComplexCoordinates 5 [⋀^Fin 4]→L[ℝ] ℂ) :=
  weightedDeterminantForm quadricWeights

def quadricEquation (z : ComplexCoordinates 5) : ℂ :=
  z 0 ^ 2 + z 3 * z 1 + z 4 * z 2

private def normalVector (z : ComplexCoordinates 5) : ComplexCoordinates 5 :=
  ![2 * z 0, z 3, z 4, z 1, z 2]

private theorem normalVector_ne_zero {z : ComplexCoordinates 5} (hz : quadricEquation z = 1) :
    normalVector z ≠ 0 := by
  intro h
  have h0 : 2 * z 0 = 0 := congrFun h 0
  have h3 : z 3 = 0 := congrFun h 1
  have h4 : z 4 = 0 := congrFun h 2
  have hp : z 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
  simp [quadricEquation, hp, h3, h4] at hz

private theorem tangent_det_eq_zero {H : Coordinates 5 → ComplexCoordinates 5} (x : Coordinates 5)
    (hH : DifferentiableAt ℝ H x) (hQ : ∀ y, quadricEquation (H y) = 1)
    (v : Fin 5 → Coordinates 5) :
    (Matrix.of fun i => fderiv ℝ H x (v i)).det = 0 := by
  let component (i : Fin 5) : Coordinates 5 →L[ℝ] ℂ :=
    ContinuousLinearMap.proj i ∘L fderiv ℝ H x
  have hd (i : Fin 5) : HasFDerivAt (fun y => H y i) (component i) x :=
    (ContinuousLinearMap.proj i : ComplexCoordinates 5 →L[ℝ] ℂ).hasFDerivAt.comp
      x hH.hasFDerivAt
  have heq := (((hd 0).pow 2).add ((hd 3).mul (hd 1))).add ((hd 4).mul (hd 2))
  have hconst : (fun y => (H y 0) ^ 2 + H y 3 * H y 1 + H y 4 * H y 2) =
      fun _ => (1 : ℂ) := funext hQ
  change HasFDerivAt (fun y => (H y 0) ^ 2 + H y 3 * H y 1 + H y 4 * H y 2) _ x at heq
  rw [hconst] at heq
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨normalVector (H x), normalVector_ne_zero (hQ x), ?_⟩
  funext i
  have h := congrArg (fun L : Coordinates 5 →L[ℝ] ℂ => L (v i))
    (heq.fderiv.symm.trans (fderiv_const_apply (1 : ℂ)))
  simp [component, ContinuousLinearMap.add_apply] at h
  change ((2 * H x 0) * (fderiv ℝ H x (v i)) 0 +
    (H x 3 * (fderiv ℝ H x (v i)) 1 + H x 1 * (fderiv ℝ H x (v i)) 3)) +
    (H x 4 * (fderiv ℝ H x (v i)) 2 + H x 2 * (fderiv ℝ H x (v i)) 4) = 0 at h
  simp [Matrix.mulVec, dotProduct, normalVector, Fin.sum_univ_succ]
  linear_combination h

noncomputable def quadricPullback {n : ℕ} (H : Coordinates n → ComplexCoordinates 5)
    (x : Coordinates n) : Coordinates n [⋀^Fin 4]→L[ℝ] ℂ :=
  (quadricForm (H x)).compContinuousLinearMap (fderiv ℝ H x)

theorem differentiableAt_quadricPullback {n : ℕ} {H : Coordinates n → ComplexCoordinates 5}
    {x : Coordinates n} (hH : ContDiffAt ℝ 2 H x) :
    DifferentiableAt ℝ (quadricPullback H) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (quadricForm.differentiableAt.comp x (hH.differentiableAt two_ne_zero))
    |>.continuousAlternatingMapCompContinuousLinearMap hdf

theorem extDeriv_quadricPullback_eq_zero (H : Coordinates 5 → ComplexCoordinates 5)
    (x : Coordinates 5) (hH : ContDiffAt ℝ 2 H x)
    (hQ : ∀ y, quadricEquation (H y) = 1) :
    extDeriv (quadricPullback H) x = 0 := by
  unfold quadricPullback
  rw [extDeriv_pullback quadricForm.differentiableAt hH (by norm_num)]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  unfold quadricForm
  rw [extDeriv_weightedDeterminantForm,
    tangent_det_eq_zero x (hH.differentiableAt two_ne_zero) hQ]
  exact mul_zero _

end Lean360
