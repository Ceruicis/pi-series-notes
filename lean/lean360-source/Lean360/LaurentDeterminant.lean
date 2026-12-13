import Lean360.LaurentDerivatives

open Filter
open scoped Topology

namespace Lean360

open Certificate

private noncomputable def liftJacobian (D : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun k => Fin.cases 0 (D k) j) i

private theorem det_liftJacobian (D : Matrix (Fin 4) (Fin 4) ℂ) :
    (liftJacobian D).det = D.det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, liftJacobian, Matrix.submatrix]
  rfl

private noncomputable def numeratorMatrix (J σ M N : ℂ) (q m n g : Fin 4 → ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of (Fin.cases ![J * σ, 2 * M, 2 * N, 0, 0]
    (fun i => ![q i, m i, n i, if i = 2 then 1 else 0, g i]))

private def omitThird {K : Type} (f : Fin 4 → K) : K × K × K := (f 0, f 1, f 3)

private theorem det_numeratorMatrix (J σ M N : ℂ) (q m n g : Fin 4 → ℂ) :
    (numeratorMatrix J σ M N q m n g).det =
      J * σ * scalarDet3 (omitThird m) (omitThird n) (omitThird g) -
      2 * M * scalarDet3 (omitThird q) (omitThird n) (omitThird g) +
      2 * N * scalarDet3 (omitThird q) (omitThird m) (omitThird g) := by
  let W := numeratorMatrix J σ M N q m n g
  change W.det = _
  rw [Matrix.det_succ_column W 3]
  rw [Finset.sum_eq_single (3 : Fin 5)]
  · have hsub : W.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove =
      ![![J * σ, 2 * M, 2 * N, 0],
        ![q 0, m 0, n 0, g 0],
        ![q 1, m 1, n 1, g 1],
        ![q 3, m 3, n 3, g 3]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [show W 3 3 = 1 from rfl, mul_one, hsub]
    norm_num
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, omitThird, scalarDet3,
      show (1 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
      show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide]
    ring
  · intro k _ hk
    have hk₀ : W k 3 = 0 := by
      fin_cases k <;> first | contradiction | rfl
    simp [hk₀]
  · simp

private noncomputable def partialColumn (x : Angles) (p : Laurent) : Fin 4 → ℂ :=
  ![valueAt x (partialA p), valueAt x (partialU p), valueAt x (partialH p), valueAt x (partialV p)]

private noncomputable def leadingColumn (x : Angles) : Fin 4 → ℂ :=
  let p := angleData outerRadius x
  ![-(1 + p.U) * p.σ - 2 * p.J * p.σ / (p.A * p.B),
    -p.A * p.σ - 2 * p.J / p.U ^ 2, p.J * p.h, -p.σ]

private theorem pairing_polynomial_values (x : Angles) (hx : (angleData outerRadius x).h ≠ 0) :
    valueAt x polyM = (angleFunctions outerRadius).M x ∧
    valueAt x polyN = (angleFunctions outerRadius).N x ∧
    valueAt x polyG = (angleFunctions outerRadius).G x := by
  have ha := angle_A_ne_zero x
  have hb := angle_B_ne_zero x
  have hu := angle_U_ne_zero x
  have hv := angle_nonzero x 3
  exact ⟨evaluate_polyM ha hb hu hx hv, evaluate_polyN ha hb hu hx hv, evaluate_polyG ha hb hu hx hv⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem angularDeterminant_eq_laurent (x : Angles) (hh : (angleData outerRadius x).h ≠ 0)
    (hd : reciprocalSlope x ≠ 0) :
    let p := angleData outerRadius x
    angularDeterminant (angleFunctions outerRadius) x = determinantValue p.A p.B p.U p.h p.v := by
  let p := angleData outerRadius x
  let F := angleFunctions outerRadius
  let a (y : Angles) := (angleData outerRadius y).A
  let u (y : Angles) := (angleData outerRadius y).U
  let h (y : Angles) := (angleData outerRadius y).h
  let v (y : Angles) := (angleData outerRadius y).v
  let d := reciprocalSlope x
  let δ := angularSlope x
  let scale : Fin 5 → ℂ := ![δ * d / p.σ, 1, 1, 1, 1]
  let W := numeratorMatrix p.J p.σ (F.M x) (F.N x) (leadingColumn x)
    (partialColumn x polyM) (partialColumn x polyN) (partialColumn x polyG)
  let D := liftJacobian (coordinateJacobian x)
  have hx := (differentiableAt_pairingH x).continuousAt.eventually_ne hh
  have hm : (fun y => valueAt y polyM) =ᶠ[𝓝 x] F.M := hx.mono (fun y hy => (pairing_polynomial_values y hy).1)
  have hn : (fun y => valueAt y polyN) =ᶠ[𝓝 x] F.N := hx.mono (fun y hy => (pairing_polynomial_values y hy).2.1)
  have hg : (fun y => valueAt y polyG) =ᶠ[𝓝 x] F.G := hx.mono (fun y hy => (pairing_polynomial_values y hy).2.2)
  have hf (w : Angles) : fderiv ℝ F.F x w = fderiv ℝ h x w := by
    change fderiv ℝ (fun y => h y - 1) x w = _
    rw [angle_fderiv_sub (f := h) (g := fun _ => (1 : ℂ))
      (differentiableAt_pairingH x) (differentiableAt_const _), angle_fderiv_const, sub_zero]
  have hσ : p.σ ≠ 0 := by rw [← reciprocalSlope_sq x]; exact pow_ne_zero _ hd
  have hQ : F.Q x = δ * d * p.J := rfl
  let L : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of (Fin.cases ![F.Q x, 2 * F.M x, 2 * F.N x, 0, 0]
    (fun j : Fin 4 => let w := coordinateVector j
      ![fderiv ℝ F.Q x w, fderiv ℝ F.M x w, fderiv ℝ F.N x w,
        fderiv ℝ F.F x w, fderiv ℝ F.G x w]))
  let tail (k : Fin 4) : Fin 5 → ℂ :=
    ![leadingColumn x k, partialColumn x polyM k, partialColumn x polyN k,
      if k = 2 then 1 else 0, partialColumn x polyG k]
  have hmatrix : L = Matrix.of (fun i j => scale j * (D * W) i j) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [L, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ, D, liftJacobian,
        Fin.cases_zero, Fin.cases_succ, zero_mul, one_mul]
      fin_cases j <;> simp [scale, W, numeratorMatrix, hQ]
      field_simp
    · let w := coordinateVector i
      have hqD : fderiv ℝ F.Q x w = scale 0 *
          (fderiv ℝ a x w * leadingColumn x 0 + fderiv ℝ u x w * leadingColumn x 1 +
           fderiv ℝ h x w * leadingColumn x 2 + fderiv ℝ v x w * leadingColumn x 3) := by
        simpa [scale, leadingColumn, F, a, u, h, v, p, δ, d, sub_eq_add_neg]
          using fderiv_pairingQ x w hd
      have hProd : (D * W) i.succ j = ∑ k : Fin 4, coordinateJacobian x i k * tail k j := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        change 0 * W 0 j + _ = _
        rw [zero_mul, zero_add]
        rfl
      change ![fderiv ℝ F.Q x w, fderiv ℝ F.M x w, fderiv ℝ F.N x w,
        fderiv ℝ F.F x w, fderiv ℝ F.G x w] j = scale j * (D * W) i.succ j
      rw [hProd]
      fin_cases j
      · change fderiv ℝ F.Q x w =
          scale 0 * ∑ k : Fin 4, coordinateJacobian x i k * tail k 0
        rw [hqD]
        simp [Fin.sum_univ_succ, coordinateJacobian, tail, w, a, u, h, v, add_assoc]
      · simp [scale, Fin.sum_univ_succ, coordinateJacobian, tail, w, partialColumn,
          ← hm.fderiv_eq, fderiv_valueAt _ _ hh, add_assoc]
      · simp [scale, Fin.sum_univ_succ, coordinateJacobian, tail, w, partialColumn,
          ← hn.fderiv_eq, fderiv_valueAt _ _ hh, add_assoc]
      · simp [scale, coordinateJacobian, tail, w, hf, h]
      · simp [scale, Fin.sum_univ_succ, coordinateJacobian, tail, w, partialColumn,
          ← hg.fderiv_eq, fderiv_valueAt _ _ hh, add_assoc]
  change L.det = determinantValue p.A p.B p.U p.h p.v
  rw [hmatrix, Matrix.det_mul_row, Matrix.det_mul,
    show D.det = (coordinateJacobian x).det from det_liftJacobian _, coordinateJacobian_det]
  have hscale : (∏ j, scale j) = δ * d / p.σ := by simp [scale, Fin.prod_univ_succ]
  rw [hscale]
  have hfactor : δ * d / p.σ * (p.A * δ * p.U * p.v * d) = -p.B * p.U * p.v := by
    have hA : p.A ≠ 0 := angle_A_ne_zero x
    have he : δ ^ 2 = -(p.B / p.A) := angularSlope_sq x
    have hd₂ : d ^ 2 = p.σ := reciprocalSlope_sq x
    calc
      _ = p.A * δ ^ 2 * p.U * p.v * (d ^ 2 / p.σ) := by ring
      _ = _ := by rw [he, hd₂, div_self hσ, mul_one]; field_simp
  rw [← mul_assoc, hfactor]
  have ha : p.A ≠ 0 := angle_A_ne_zero x
  have hb : p.B ≠ 0 := angle_B_ne_zero x
  have hu : p.U ≠ 0 := angle_U_ne_zero x
  have hv : p.v ≠ 0 := angle_nonzero x 3
  rw [determinantValue_expanded ha hb hu hh hv]
  rw [show W.det = _ from det_numeratorMatrix p.J p.σ (F.M x) (F.N x)
    (leadingColumn x) (partialColumn x polyM) (partialColumn x polyN) (partialColumn x polyG)]
  have hvals := pairing_polynomial_values x hh
  change _ = -p.B * p.U * p.v * (p.J * p.σ * _ -
    2 * valueAt x polyM * _ + 2 * valueAt x polyN * _)
  rw [hvals.1, hvals.2.1]
  rfl

end Lean360
