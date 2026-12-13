import Lean360.AngularDeterminant
import Lean360.Localization

open MeasureTheory Filter Set
open scoped Topology

namespace Lean360

def realParts (f g : Angles → ℂ) (x : Angles) : Angles :=
  ![(f x).re, (f x).im, (g x).re, (g x).im]

theorem contDiff_realParts {n : WithTop ℕ∞} {f g : Angles → ℂ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n (realParts f g) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.comp hf
  · exact Complex.imCLM.contDiff.comp hf
  · exact Complex.reCLM.contDiff.comp hg
  · exact Complex.imCLM.contDiff.comp hg

def quadricResidual (z : Angles → ComplexCoordinates 5) : Angles → Angles :=
  realParts (fun x => z x 3) (fun x => z x 4)

theorem quadricResidual_eq_zero (z : Angles → ComplexCoordinates 5) (x : Angles) :
    quadricResidual z x = 0 ↔ z x 3 = 0 ∧ z x 4 = 0 := by
  constructor
  · intro h
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  · rintro ⟨hF, hG⟩
    funext j
    fin_cases j <;> simp [quadricResidual, realParts, hF, hG]

theorem realJacobian_eq_fderiv_det (f : AngularFunctions) (x : Angles)
    (hf : DifferentiableAt ℝ f.F x) (hg : DifferentiableAt ℝ f.G x) :
    realJacobian f x = (fderiv ℝ (realParts f.F f.G) x).det := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix']
  unfold realJacobian
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  have h : DifferentiableAt ℝ (realParts f.F f.G) x := by
    apply differentiableAt_pi.mpr
    intro k
    fin_cases k
    · exact Complex.reCLM.differentiableAt.comp x hf
    · exact Complex.imCLM.differentiableAt.comp x hf
    · exact Complex.reCLM.differentiableAt.comp x hg
    · exact Complex.imCLM.differentiableAt.comp x hg
  let pr : Angles →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := (pr.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  have hv := congrArg (fun L : Angles →L[ℝ] ℝ => L (Pi.single j 1)) he
  fin_cases i <;> exact hv

private noncomputable def derivativeColumn (w : Angles → ℂ) (θ : Angles) (a : ℂ) :
    Fin 5 → ℂ :=
  Fin.cons (a * w θ) (fun i => fderiv ℝ w θ (coordinateVector i))

private theorem derivativeColumn_add (f g : Angles → ℂ) (θ : Angles) (a : ℂ)
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    derivativeColumn (f + g) θ a = derivativeColumn f θ a + derivativeColumn g θ a := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [derivativeColumn, mul_add]
  · simp [derivativeColumn, fderiv_add hf hg]

private theorem derivativeColumn_mul (g : Angles → ℂ) (θ : Angles) (a c : ℂ)
    (hg : DifferentiableAt ℝ g θ) :
    derivativeColumn (fun x => c * g x) θ a = c • derivativeColumn g θ a := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [derivativeColumn, mul_left_comm]
  · letI := continuousSMulRealComplex
    exact congrArg (fun L : Angles →L[ℝ] ℂ => L (coordinateVector k))
      (hg.hasFDerivAt.const_mul c).fderiv

private theorem weightedJacobian_col (z : Angles → ComplexCoordinates 5) (θ : Angles)
    (hz : DifferentiableAt ℝ z θ) (j : Fin 5) :
    (fun i => weightedJacobian z θ i j) =
      derivativeColumn (fun x => z x j) θ (quadricWeights j) := by
  funext i
  refine Fin.cases rfl (fun k => ?_) i
  let pr : ComplexCoordinates 5 →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have h := (pr.hasFDerivAt.comp θ hz.hasFDerivAt).fderiv
  exact (congrArg (fun L : Angles →L[ℝ] ℂ => L (coordinateVector k)) h).symm

noncomputable def unnormalizedDeformation (z : Angles → ComplexCoordinates 5)
    (c : ℂ) (x : Angles) : ComplexCoordinates 5 :=
  ![z x 0, z x 1 + c * (starRingEnd ℂ) (z x 3), z x 2 + c * (starRingEnd ℂ) (z x 4),
    z x 3, z x 4]

theorem contDiff_unnormalizedDeformation {n : WithTop ℕ∞} {z : Angles → ComplexCoordinates 5}
    (hz : ContDiff ℝ n z) (c : ℂ) :
    ContDiff ℝ n (unnormalizedDeformation z c) := by
  have h (i : Fin 5) := contDiff_pi.mp hz i
  have hc (i : Fin 5) := Complex.conjCLE.toContinuousLinearMap.contDiff.comp (h i)
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact h 0
  · exact (h 1).add (contDiff_const.mul (hc 3))
  · exact (h 2).add (contDiff_const.mul (hc 4))
  · exact h 3
  · exact h 4

private noncomputable def columnF (z : Angles → ComplexCoordinates 5) (x : Angles) : Fin 5 → ℂ :=
  derivativeColumn (fun y => (starRingEnd ℂ) (z y 3)) x 2

private noncomputable def columnG (z : Angles → ComplexCoordinates 5) (x : Angles) : Fin 5 → ℂ :=
  derivativeColumn (fun y => (starRingEnd ℂ) (z y 4)) x 2

noncomputable def localizationCoefficients (z : Angles → ComplexCoordinates 5) (x : Angles) :
    ℂ × ℂ × ℂ :=
  let J := weightedJacobian z x
  let F := columnF z x
  let G := columnG z x
  (J.det, (J.updateCol 1 F).det + (J.updateCol 2 G).det, ((J.updateCol 1 F).updateCol 2 G).det)

private theorem commute_updateCol (J : Matrix (Fin 5) (Fin 5) ℂ) (u v : Fin 5 → ℂ) :
    (J.updateCol 1 u).updateCol 2 v = (J.updateCol 2 v).updateCol 1 u := by
  ext i j
  fin_cases j <;> simp [Matrix.updateCol]

set_option maxRecDepth 4096 in
theorem unnormalizedDeformation_det (z : Angles → ComplexCoordinates 5) (hz : ContDiff ℝ 2 z)
    (x : Angles) (c : ℂ) :
    (weightedJacobian (unnormalizedDeformation z c) x).det =
      (localizationCoefficients z x).1 + c * (localizationCoefficients z x).2.1 +
        c ^ 2 * (localizationCoefficients z x).2.2 := by
  let J := weightedJacobian z x
  let F := columnF z x
  let G := columnG z x
  let m := fun i => J i 1
  let n := fun i => J i 2
  have hd := (hz.differentiable (by decide)) x
  have hd' := ((contDiff_unnormalizedDeformation hz c).differentiable (by decide)) x
  have hcol (i : Fin 5) : DifferentiableAt ℝ (fun y => z y i) x :=
    (ContinuousLinearMap.proj i : ComplexCoordinates 5 →L[ℝ] ℂ).differentiableAt.comp x hd
  have hconj (i : Fin 5) : DifferentiableAt ℝ (fun y => (starRingEnd ℂ) (z y i)) x :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x (hcol i)
  have hM : weightedJacobian (unnormalizedDeformation z c) x =
      (J.updateCol 1 (m + c • F)).updateCol 2 (n + c • G) := by
    ext i j
    have hi := congrFun (weightedJacobian_col _ _ hd' j) i
    rw [hi]
    fin_cases j
    · simp only [Matrix.updateCol, Matrix.of_apply]
      exact (congrFun (weightedJacobian_col _ _ hd 0) i).symm
    · simp only [Matrix.updateCol, Fin.isValue, Matrix.of_apply]
      change derivativeColumn ((fun y => z y 1) + (fun y => c * (starRingEnd ℂ) (z y 3))) x 2 i =
        (m + c • F) i
      rw [derivativeColumn_add _ _ _ _ (hcol 1) ((hconj 3).const_mul c),
        derivativeColumn_mul _ _ _ _ (hconj 3)]
      rw [show m = derivativeColumn (fun y => z y 1) x 2 from weightedJacobian_col _ _ hd 1]
      rfl
    · simp only [Matrix.updateCol, Fin.isValue, Matrix.of_apply]
      change derivativeColumn ((fun y => z y 2) + (fun y => c * (starRingEnd ℂ) (z y 4))) x 2 i =
        (n + c • G) i
      rw [derivativeColumn_add _ _ _ _ (hcol 2) ((hconj 4).const_mul c),
        derivativeColumn_mul _ _ _ _ (hconj 4)]
      rw [show n = derivativeColumn (fun y => z y 2) x 2 from weightedJacobian_col _ _ hd 2]
      rfl
    · simp only [Matrix.updateCol, Matrix.of_apply]
      exact (congrFun (weightedJacobian_col _ _ hd 3) i).symm
    · simp only [Matrix.updateCol, Matrix.of_apply]
      exact (congrFun (weightedJacobian_col _ _ hd 4) i).symm
  rw [hM, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have hbase (v : Fin 5 → ℂ) :
      (J.updateCol 2 v).updateCol 1 m = J.updateCol 2 v := by
    ext i j
    fin_cases j <;> simp [Matrix.updateCol, m]
  rw [commute_updateCol J _ n, commute_updateCol J _ G]
  simp only [Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hbase]
  rw [← commute_updateCol J F n, ← commute_updateCol J F G]
  have hn : (J.updateCol 1 F).updateCol 2 n = J.updateCol 1 F := by
    ext i j
    fin_cases j <;> simp [Matrix.updateCol, n]
  have hn0 : J.updateCol 2 n = J := by
    ext i j
    fin_cases j <;> simp [Matrix.updateCol, n]
  rw [hn, hn0]
  change _ = J.det + c * ((J.updateCol 1 F).det + (J.updateCol 2 G).det) +
    c ^ 2 * ((J.updateCol 1 F).updateCol 2 G).det
  ring

private def complexChangeOfBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![1, 0, 1, 0], ![-Complex.I, 0, Complex.I, 0],
    ![0, 1, 0, 1], ![0, -Complex.I, 0, Complex.I]]

private theorem complexChangeOfBasis_det : complexChangeOfBasis.det = 4 := by
  rw [Matrix.det_succ_row_zero]
  simp [complexChangeOfBasis, Matrix.det_fin_three, Fin.sum_univ_succ, Complex.I_mul_I,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 by decide]
  norm_num [Complex.I_mul_I]

set_option maxRecDepth 4096 in
theorem localizationCoefficients_at_zero (z : Angles → ComplexCoordinates 5) (x : Angles)
    (hz : ContDiff ℝ 2 z) (hF : z x 3 = 0) (hG : z x 4 = 0) :
    (localizationCoefficients z x).2.2 =
      4 * z x 0 * ((fderiv ℝ (quadricResidual z) x).det : ℂ) := by
  let J := (weightedJacobian z x).updateCol 1 (columnF z x) |>.updateCol 2 (columnG z x)
  let R := fderiv ℝ (quadricResidual z) x
  let A : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix' R.toLinearMap
  have hd := (hz.differentiable (by decide)) x
  have hcol (i : Fin 5) : DifferentiableAt ℝ (fun y => z y i) x :=
    (ContinuousLinearMap.proj i : ComplexCoordinates 5 →L[ℝ] ℂ).differentiableAt.comp x hd
  have hr := ((contDiff_realParts (contDiff_pi.mp hz 3) (contDiff_pi.mp hz 4)).differentiable
    (by decide)) x
  have hconj (k : Fin 5) (v : Angles) : fderiv ℝ (fun y => (starRingEnd ℂ) (z y k)) x v =
      (starRingEnd ℂ) (fderiv ℝ (fun y => z y k) x v) :=
    congrArg (fun L : Angles →L[ℝ] ℂ => L v)
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hcol k).hasFDerivAt).fderiv
  have ha (i : Fin 4) :
      let F := fderiv ℝ (fun y => z y 3) x (coordinateVector i)
      let G := fderiv ℝ (fun y => z y 4) x (coordinateVector i)
      ∀ j, A j i = ![F.re, F.im, G.re, G.im] j := by
    intro F G j
    have hp := (ContinuousLinearMap.proj j : Angles →L[ℝ] ℝ).hasFDerivAt.comp x hr.hasFDerivAt
    have h := congrArg (fun L : Angles →L[ℝ] ℝ => L (coordinateVector i)) hp.fderiv
    have hpart (p : ℂ →L[ℝ] ℝ) (k : Fin 5) :=
      congrArg (fun L : Angles →L[ℝ] ℝ => L (coordinateVector i))
        (p.hasFDerivAt.comp x (hcol k).hasFDerivAt).fderiv
    fin_cases j
    · exact h.symm.trans (hpart Complex.reCLM 3)
    · exact h.symm.trans (hpart Complex.imCLM 3)
    · exact h.symm.trans (hpart Complex.reCLM 4)
    · exact h.symm.trans (hpart Complex.imCLM 4)
  have hsub : J.submatrix Fin.succ Fin.succ =
      (A.transpose.map Complex.ofRealHom) * complexChangeOfBasis := by
    ext i j
    have hw (k : Fin 5) : weightedJacobian z x i.succ k =
        fderiv ℝ (fun y => z y k) x (coordinateVector i) :=
      congrFun (weightedJacobian_col _ _ hd k) i.succ
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ, Complex.ofRealHom_eq_coe, ha]
    fin_cases j <;>
      simp [J, Matrix.updateCol, columnF, columnG, derivativeColumn, complexChangeOfBasis,
        hw, hconj] <;>
      (apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im])
  have hrow : ∀ j, J 0 j = if j = 0 then z x 0 else 0 := by
    intro j
    fin_cases j <;> simp [J, Matrix.updateCol, columnF, columnG, derivativeColumn,
      weightedJacobian, quadricWeights, hF, hG]
  change J.det = _
  rw [Matrix.det_succ_row_zero]
  simp [hrow, Fin.succAbove_zero]
  have hmap : (A.transpose.map Complex.ofRealHom).det = (A.det : ℂ) := by
    have hm := (Complex.ofRealHom.map_det A.transpose).symm
    simpa only [Matrix.det_transpose, Complex.ofRealHom_eq_coe] using hm
  have ha' : A.det = R.det := LinearMap.det_toMatrix' _
  rw [hsub, Matrix.det_mul, hmap, ha', complexChangeOfBasis_det]
  ring

private theorem continuous_derivativeColumn {w : Angles → ℂ} (hw : ContDiff ℝ 2 w) (a : ℂ) :
    Continuous (fun x => derivativeColumn w x a) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_const.mul hw.continuous
  · exact (hw.continuous_fderiv (by decide)).clm_apply continuous_const

theorem continuous_localizationCoefficients {z : Angles → ComplexCoordinates 5}
    (hz : ContDiff ℝ 2 z) : Continuous (localizationCoefficients z) := by
  have h (i : Fin 5) := contDiff_pi.mp hz i
  have hc (i : Fin 5) := Complex.conjCLE.toContinuousLinearMap.contDiff.comp (h i)
  have hJ : Continuous (weightedJacobian z) := by
    apply continuous_matrix
    intro i j
    have he : (fun x => weightedJacobian z x i j) =
        fun x => derivativeColumn (fun y => z y j) x (quadricWeights j) i := by
      funext x
      exact congrFun (weightedJacobian_col _ _ (hz.differentiable (by decide) x) j) i
    rw [he]
    exact continuous_pi_iff.mp (continuous_derivativeColumn (h j) _) i
  have hupdate {J : Angles → Matrix (Fin 5) (Fin 5) ℂ} (hJ : Continuous J)
      {col : Angles → Fin 5 → ℂ} (hcol : Continuous col) (j : Fin 5) :
      Continuous (fun x => (J x).updateCol j (col x)) := by
    apply continuous_matrix
    intro i k
    by_cases h : j = k
    · subst k
      simpa [Matrix.updateCol] using continuous_pi_iff.mp hcol i
    · have he : (fun x => (J x).updateCol j (col x) i k) = fun x => J x i k := by
        funext x
        simp [Matrix.updateCol, Ne.symm h]
      rw [he]
      exact (continuous_apply k).comp ((continuous_apply i).comp hJ)
  have hF : Continuous (columnF z) := continuous_derivativeColumn (hc 3) 2
  have hG : Continuous (columnG z) := continuous_derivativeColumn (hc 4) 2
  have h₁ := hupdate hJ hF 1
  have h₂ := hupdate hJ hG 2
  have h₃ := hupdate h₁ hG 2
  have hdet {M : Angles → Matrix (Fin 5) (Fin 5) ℂ} (h : Continuous M) :
      Continuous (fun x => (M x).det) := by
    simp_rw [Matrix.det_apply']
    apply continuous_finset_sum
    intro σ _
    apply continuous_const.mul
    apply continuous_finset_prod
    intro j _
    exact (continuous_apply j).comp ((continuous_apply (σ j)).comp h)
  exact (hdet hJ).prodMk (((hdet h₁).add (hdet h₂)).prodMk (hdet h₃))

private theorem deformationDenominator_eq (z : Angles → ComplexCoordinates 5) (x : Angles) (t : ℝ) :
    deformationDenominator (z x) t = 1 + squareRadius (t • quadricResidual z x) := by
  simp [deformationDenominator, squareRadius, quadricResidual, realParts, Fin.sum_univ_succ,
    Complex.normSq_apply]
  ring

set_option maxRecDepth 4096 in
theorem quadricPullback_deform_eq (z : Angles → ComplexCoordinates 5) (hz : ContDiff ℝ 2 z)
    (x : Angles) (t : ℝ) :
    quadricPullback (fun y => deformQuadric (z y) t) x coordinateVector =
      radialKernel (t • quadricResidual z x) •
        ((localizationCoefficients z x).1 + (t : ℂ) ^ 2 * (localizationCoefficients z x).2.1 +
          (t : ℂ) ^ 4 * (localizationCoefficients z x).2.2) := by
  let D (y : Angles) := deformationDenominator (z y) t
  let c (y : Angles) : ℂ := (Real.sqrt (D y) : ℂ)⁻¹
  let w := unnormalizedDeformation z ((t : ℂ) ^ 2)
  have hp (y : Angles) : 0 < D y := deformationDenominator_pos (z y) t
  have he (y : Angles) : ((Real.sqrt (D y) : ℂ) ^ (2 : ℕ)) = (D y : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hp y).le]
  have hscale : (fun y => deformQuadric (z y) t) = scaleTuple c w := by
    funext y j
    fin_cases j
    · change z y 0 / (Real.sqrt (D y) : ℂ) = c y ^ (1 : ℕ) * z y 0
      simp [c, div_eq_mul_inv, mul_comm]
    · change w y 1 / (D y : ℂ) = c y ^ (2 : ℕ) * w y 1
      rw [show c y ^ (2 : ℕ) = (D y : ℂ)⁻¹ by
        change ((Real.sqrt (D y) : ℂ)⁻¹) ^ (2 : ℕ) = _
        rw [inv_pow, he]]
      rw [div_eq_mul_inv, mul_comm]
    · change w y 2 / (D y : ℂ) = c y ^ (2 : ℕ) * w y 2
      rw [show c y ^ (2 : ℕ) = (D y : ℂ)⁻¹ by
        change ((Real.sqrt (D y) : ℂ)⁻¹) ^ (2 : ℕ) = _
        rw [inv_pow, he]]
      rw [div_eq_mul_inv, mul_comm]
    · change z y 3 = c y ^ (0 : ℕ) * z y 3
      simp
    · change z y 4 = c y ^ (0 : ℕ) * z y 4
      simp
  have hD : ContDiff ℝ 2 D := by
    unfold D deformationDenominator
    have h₃ := contDiff_pi.mp hz 3
    have h₄ := contDiff_pi.mp hz 4
    have hns : ContDiff ℝ 2 Complex.normSq :=
      (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact contDiff_const.add (contDiff_const.mul ((hns.comp h₃).add (hns.comp h₄)))
  have hdc : DifferentiableAt ℝ c x := by
    have hd : ContDiff ℝ 2 (fun y => (Real.sqrt (D y))⁻¹) :=
      (hD.sqrt (fun y => (hp y).ne')).inv (fun y => (Real.sqrt_pos.2 (hp y)).ne')
    have hc := Complex.ofRealCLM.contDiff.comp hd
    have hfun : c = fun y => (((Real.sqrt (D y))⁻¹ : ℝ) : ℂ) :=
      funext fun y => by simp [c]
    rw [hfun]
    exact hc.differentiable (by decide) x
  have hc0 : c x ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hp x)).ne')
  have hw := (contDiff_unnormalizedDeformation hz ((t : ℂ) ^ 2)).differentiable (by decide) x
  have hc₅ : c x ^ (5 : ℕ) = (radialKernel (t • quadricResidual z x) : ℂ) := by
    change ((Real.sqrt (D x) : ℂ)⁻¹) ^ (5 : ℕ) = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hp x).le, ← Real.rpow_natCast, ← Real.rpow_mul (hp x).le]
    unfold radialKernel
    rw [show (-(1 / 2 : ℝ)) * (5 : ℕ) = -(5 / 2 : ℝ) by norm_num,
      show D x = _ from deformationDenominator_eq z x t]
  rw [hscale, quadricPullback_coordinate_eval, weightedJacobian_scaleTuple _ _ _ hdc hw hc0,
    unnormalizedDeformation_det z hz, hc₅]
  rw [show ((t : ℂ) ^ (2 : ℕ)) ^ (2 : ℕ) = (t : ℂ) ^ (4 : ℕ) from (pow_mul _ 2 2).symm]
  rfl

end Lean360
