import Lean360.QuadricDeformation
import Mathlib.LinearAlgebra.Matrix.Block

namespace Lean360

def powerWeights : Fin 5 → ℕ := ![1, 2, 2, 0, 0]

theorem quadricWeights_eq (i : Fin 5) : quadricWeights i = (powerWeights i : ℂ) := by
  fin_cases i <;> norm_num [quadricWeights, powerWeights]

def angularTuple (f : AngularFunctions) (θ : Angles) : ComplexCoordinates 5 :=
  ![f.Q θ, f.M θ, f.N θ, f.F θ, f.G θ]

private theorem fderiv_coordinate (z : Angles → ComplexCoordinates 5) (θ : Angles)
    (hz : DifferentiableAt ℝ z θ) (j : Fin 5) (v : Angles) :
    fderiv ℝ (fun x => z x j) θ v = fderiv ℝ z θ v j := by
  have h := ((ContinuousLinearMap.proj j : ComplexCoordinates 5 →L[ℝ] ℂ).hasFDerivAt.comp
    θ hz.hasFDerivAt).fderiv
  exact congrArg (fun L : Angles →L[ℝ] ℂ => L v) h

noncomputable def weightedJacobian (z : Angles → ComplexCoordinates 5) (θ : Angles) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of (Fin.cons (fun j => quadricWeights j * z θ j)
    (fun i => fderiv ℝ z θ (coordinateVector i)))

theorem quadricPullback_coordinate_eval (z : Angles → ComplexCoordinates 5) (θ : Angles) :
    quadricPullback z θ coordinateVector = (weightedJacobian z θ).det := by
  simp [quadricPullback, quadricForm, weightedJacobian, Function.comp_def]

theorem angularDeterminant_eq_tuple (f : AngularFunctions) (θ : Angles)
    (h : DifferentiableAt ℝ (angularTuple f) θ) :
    angularDeterminant f θ = (weightedJacobian (angularTuple f) θ).det := by
  unfold angularDeterminant weightedJacobian
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · fin_cases j <;> simp [angularTuple, quadricWeights]
  · rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, ← fderiv_coordinate _ _ h]
    fin_cases j <;> rfl

private noncomputable def rowAddition (w : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  1 + Matrix.of (fun i j => if j = 0 then w i else 0)

private theorem rowAddition_det (w : Fin 5 → ℂ) (h₀ : w 0 = 0) :
    (rowAddition w).det = 1 := by
  have hTri : (rowAddition w).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [rowAddition, hj, ne_of_lt hij]
  rw [Matrix.det_of_lowerTriangular _ hTri]
  exact Finset.prod_eq_one fun i _ => by by_cases hi : i = 0 <;> simp [rowAddition, hi, h₀]

private theorem rowAddition_mul_apply (w : Fin 5 → ℂ) (M : Matrix (Fin 5) (Fin 5) ℂ)
    (i j : Fin 5) : (rowAddition w * M) i j = M i j + w i * M 0 j := by
  unfold rowAddition
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  simp [Matrix.mul_apply, ite_mul]

noncomputable def scaleTuple (c : Angles → ℂ) (z : Angles → ComplexCoordinates 5)
    (x : Angles) (j : Fin 5) : ℂ := c x ^ powerWeights j * z x j

private theorem pow_derivative_coefficient (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    (n : ℂ) * c ^ (n - 1) = (n : ℂ) * c ^ n / c := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

theorem continuousSMulRealComplex : ContinuousSMul ℝ ℂ := ⟨by
  change Continuous (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2)
  exact (Complex.ofRealCLM.continuous.comp continuous_fst).mul continuous_snd⟩

theorem weightedJacobian_scaleTuple (c : Angles → ℂ) (z : Angles → ComplexCoordinates 5)
    (θ : Angles) (hc : DifferentiableAt ℝ c θ) (hz : DifferentiableAt ℝ z θ) (h₀ : c θ ≠ 0) :
    (weightedJacobian (scaleTuple c z) θ).det = c θ ^ 5 * (weightedJacobian z θ).det := by
  letI := continuousSMulRealComplex
  let gain : Fin 5 → ℂ := Fin.cons 0 (fun i => fderiv ℝ c θ (coordinateVector i) / c θ)
  let M := weightedJacobian z θ
  let scale := Matrix.diagonal (fun j => c θ ^ powerWeights j)
  have hd (j : Fin 5) (v : Angles) :
      fderiv ℝ (fun x => scaleTuple c z x j) θ v =
        (fderiv ℝ z θ v j + (fderiv ℝ c θ v / c θ) * quadricWeights j * z θ j) *
          c θ ^ powerWeights j := by
    let pr : ComplexCoordinates 5 →L[ℝ] ℂ := ContinuousLinearMap.proj j
    have hpr : HasFDerivAt (fun x => z x j) (pr ∘L fderiv ℝ z θ) θ :=
      pr.hasFDerivAt.comp θ hz.hasFDerivAt
    have hp := ((hc.hasFDerivAt.pow (powerWeights j)).mul hpr).fderiv
    have he := congrArg (fun L : Angles →L[ℝ] ℂ => L v) hp
    change fderiv ℝ (fun x => scaleTuple c z x j) θ v =
      c θ ^ powerWeights j * fderiv ℝ z θ v j +
        z θ j * ((powerWeights j • c θ ^ (powerWeights j - 1)) * fderiv ℝ c θ v) at he
    rw [he, nsmul_eq_mul, pow_derivative_coefficient _ h₀, quadricWeights_eq]
    field_simp
  have hScaled : DifferentiableAt ℝ (scaleTuple c z) θ := by
    refine differentiableAt_pi.mpr fun j => ?_
    have hj := (ContinuousLinearMap.proj j : ComplexCoordinates 5 →L[ℝ] ℂ).differentiableAt.comp θ hz
    exact (hc.pow _).mul hj
  have heq : weightedJacobian (scaleTuple c z) θ = rowAddition gain * M * scale := by
    ext i j
    rw [Matrix.mul_diagonal, rowAddition_mul_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [weightedJacobian, scaleTuple, gain, M]
      ring
    · simpa [weightedJacobian, gain, M, mul_assoc, fderiv_coordinate _ _ hScaled] using
        hd j (coordinateVector k)
  rw [heq, Matrix.det_mul, Matrix.det_mul, rowAddition_det gain rfl, one_mul]
  have hs : scale.det = c θ ^ 5 := by
    simp [scale, powerWeights, Fin.prod_univ_succ, pow_succ]
    ring
  rw [hs, mul_comm]

end Lean360
