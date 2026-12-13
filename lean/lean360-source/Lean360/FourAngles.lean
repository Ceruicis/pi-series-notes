import Lean360.OuterAverage
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory

namespace Lean360

structure PairingData (K : Type*) where
  A : K
  B : K
  U : K
  h : K
  v : K

namespace PairingData

variable {K : Type*} [Field K]

def T (p : PairingData K) : K := 12 - p.A * (3 * p.h + p.U * p.h ^ 3) - p.v
def J (p : PairingData K) : K := p.B - p.A * p.U - p.v
def σ (p : PairingData K) : K := p.h ^ 2 + 4 / p.U
def F (p : PairingData K) : K := p.h - 1
def G (p : PairingData K) : K := p.A * p.U ^ 2 + (p.B + p.U) * p.v
def M (p : PairingData K) : K :=
  -p.A * (3 + p.U * (p.h ^ 2 + p.h + 1)) * (p.T + p.J + 2 * p.B) +
    p.B / p.A * (p.h + 1) * p.J ^ 2
def N (p : PairingData K) : K := 4 + 4 * (p.B - p.v) ^ 2 / (p.A * p.U * p.v)

theorem square_identity (p : PairingData K)
    (hAB : p.A + p.B = 4) (ha : p.A ≠ 0) (hu : p.U ≠ 0) (hv : p.v ≠ 0) :
    p.T ^ 2 + 4 * p.B ^ 2 * p.U / p.v =
      -(p.B / p.A) * p.σ * p.J ^ 2 + p.F * p.M + p.G * p.N := by
  rcases p with ⟨A, B, U, h, v⟩
  dsimp [T, J, σ, F, G, M, N] at *
  have hB : B = 4 - A := eq_sub_of_add_eq' hAB
  subst B
  field_simp
  ring

end PairingData

abbrev Angles := Fin 4 → ℝ

structure AngularFunctions where
  Q : Angles → ℂ
  M : Angles → ℂ
  N : Angles → ℂ
  F : Angles → ℂ
  G : Angles → ℂ
  Y : Angles → ℂ

noncomputable def circleA (q : ℂ) : ℂ := 2 + q + q⁻¹
noncomputable def circleB (q : ℂ) : ℂ := 2 - q - q⁻¹

theorem circleA_add_circleB (q : ℂ) : circleA q + circleB q = 4 := by
  unfold circleA circleB
  ring

noncomputable def pairingData (q r u v : ℂ) : PairingData ℂ :=
  ⟨circleA q, circleB q, circleA q ^ 2 / (r * u ^ 2),
    (r - 1) * u / circleA q, v⟩

noncomputable def pointQ (q r u v : ℂ) : ℂ :=
  (q - 1) / (q + 1) * ((r + 1) * u / circleA q) * (pairingData q r u v).J

noncomputable def pointY (p : PairingData ℂ) : ℂ :=
  p.T * (1 + 4 * p.B ^ 2 * p.U / (p.v * p.T ^ 2)) ^ ((2 : ℂ)⁻¹)

theorem pointY_sq (p : PairingData ℂ) (ht : p.T ≠ 0) (hv : p.v ≠ 0) :
    pointY p ^ 2 = p.T ^ 2 + 4 * p.B ^ 2 * p.U / p.v := by
  unfold pointY
  rw [mul_pow, Complex.cpow_ofNat_inv_pow _ 2]
  field_simp

theorem pointQ_sq (q r u v : ℂ) (hq : q ≠ 0) (hq₁ : q + 1 ≠ 0)
    (hu : u ≠ 0) (ha : circleA q ≠ 0) :
    pointQ q r u v ^ 2 =
      -((pairingData q r u v).B / (pairingData q r u v).A) *
        (pairingData q r u v).σ * (pairingData q r u v).J ^ 2 := by
  have hδ : ((q - 1) / (q + 1)) ^ 2 = -(circleB q / circleA q) := by
    have hA : circleA q = (q + 1) ^ 2 / q := by
      unfold circleA
      field_simp
      ring
    have hB : circleB q = -(q - 1) ^ 2 / q := by
      unfold circleB
      field_simp
      ring
    rw [hA, hB]
    field_simp
  have hd : (((r + 1) * u) / circleA q) ^ 2 = (pairingData q r u v).σ := by
    unfold pairingData PairingData.σ
    dsimp
    field_simp
    ring
  simp only [pointQ, mul_pow, hδ, hd, pairingData]

theorem point_square (q r u v : ℂ) (hq : q ≠ 0) (hq₁ : q + 1 ≠ 0)
    (hr : r ≠ 0) (hu : u ≠ 0) (ha : circleA q ≠ 0) (hv : v ≠ 0)
    (ht : (pairingData q r u v).T ≠ 0) :
    pointY (pairingData q r u v) ^ 2 = pointQ q r u v ^ 2 +
      (pairingData q r u v).F * (pairingData q r u v).M +
      (pairingData q r u v).G * (pairingData q r u v).N := by
  rw [pointY_sq _ ht hv, pointQ_sq q r u v hq hq₁ hu ha]
  apply PairingData.square_identity _ (circleA_add_circleB q) ha _ hv
  exact div_ne_zero (pow_ne_zero _ ha) (mul_ne_zero hr (pow_ne_zero _ hu))

theorem radial_length_eq_one {l : ℝ} (hl : 0 < l) (hle : l ≤ 2)
    (h : l ^ 5 = |4 - 2 * l - l ^ 2|) : l = 1 := by
  by_cases hs : 0 ≤ 4 - 2 * l - l ^ 2
  · rw [abs_of_nonneg hs] at h
    rcases lt_trichotomy l 1 with hlt | heq | hgt
    · have h₂ : l ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
      have h₅ : l ^ 5 ≤ (1 : ℝ) ^ 5 := by gcongr
      simp only [one_pow] at h₂ h₅
      linarith
    · exact heq
    · have h₂ : (1 : ℝ) ^ 2 ≤ l ^ 2 := by gcongr
      have h₅ : (1 : ℝ) ^ 5 ≤ l ^ 5 := by gcongr
      simp only [one_pow] at h₂ h₅
      linarith
  · rw [abs_of_neg (lt_of_not_ge hs)] at h
    have hl₁ : 1 < l := by
      by_contra! hle₁
      have h₂ : l ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
      simp only [one_pow] at h₂
      apply hs
      linarith
    have hpow : l ^ 2 < l ^ 5 := pow_lt_pow_right₀ hl₁ (by decide)
    linarith

noncomputable def anglePoint (ρ : ℝ) (θ : Angles) (i : Fin 4) : ℂ :=
  (![ρ, 1, 2, 2] i : ℝ) * Complex.exp (Complex.I * (θ i : ℂ))

noncomputable def angleData (ρ : ℝ) (θ : Angles) : PairingData ℂ :=
  pairingData (anglePoint ρ θ 0) (anglePoint ρ θ 1) (anglePoint ρ θ 2) (anglePoint ρ θ 3)

noncomputable def angleFunctions (ρ : ℝ) : AngularFunctions where
  Q θ := pointQ (anglePoint ρ θ 0) (anglePoint ρ θ 1) (anglePoint ρ θ 2) (anglePoint ρ θ 3)
  M θ := (angleData ρ θ).M
  N θ := (angleData ρ θ).N
  F θ := (angleData ρ θ).F
  G θ := (angleData ρ θ).G
  Y θ := pointY (angleData ρ θ)

noncomputable def angularDeterminant (f : AngularFunctions) (θ : Angles) : ℂ :=
  (Matrix.of fun i : Fin 5 =>
    Fin.cases ![f.Q θ, 2 * f.M θ, 2 * f.N θ, 0, 0] (fun j : Fin 4 =>
      let v : Angles := Pi.single j 1
      ![fderiv ℝ f.Q θ v, fderiv ℝ f.M θ v, fderiv ℝ f.N θ v, fderiv ℝ f.F θ v,
        fderiv ℝ f.G θ v]) i).det

noncomputable def realJacobian (f : AngularFunctions) (θ : Angles) : ℝ :=
  let components : Fin 4 → Angles → ℝ :=
    ![fun t => (f.F t).re, fun t => (f.F t).im, fun t => (f.G t).re, fun t => (f.G t).im]
  (Matrix.of fun i j => fderiv ℝ (components i) θ (Pi.single j 1)).det

def angularBox : Set Angles :=
  Set.pi Set.univ (fun _ : Fin 4 => Set.Ioc 0 (2 * Real.pi))

noncomputable def angularAverage (f : AngularFunctions) : ℂ :=
  (∫ θ in angularBox, angularDeterminant f θ / f.Y θ ^ 5) /
    (2 * (Real.pi : ℂ)) ^ 4

noncomputable def intersectionSum (f : AngularFunctions) (zeros : Finset Angles) : ℂ :=
  (∑ θ ∈ zeros, (f.Q θ / f.Y θ) * (Real.sign (realJacobian f θ) : ℂ)) /
    (3 * (Real.pi : ℂ) ^ 2)

theorem intersectionSum_eq (f : AngularFunctions) (zeros : Finset Angles)
    (hcard : zeros.card = 4)
    (hlocal : ∀ θ ∈ zeros, (f.Q θ / f.Y θ) * (Real.sign (realJacobian f θ) : ℂ) = 1) :
    intersectionSum f zeros = 4 / (3 * (Real.pi : ℂ) ^ 2) := by
  unfold intersectionSum
  rw [Finset.sum_congr rfl hlocal]
  simp [hcard]

theorem chow360_of_angular_average (ρ : ℝ)
    (hExpansion : outerAverage = 270 * (angularAverage (angleFunctions ρ)).re)
    (hEvaluation : angularAverage (angleFunctions ρ) = 4 / (3 * (Real.pi : ℂ) ^ 2)) :
    HasSum term (360 / Real.pi ^ 2) := by
  apply identity_iff_tsum_eq.mpr
  rw [← outerAverage_eq_tsum, hExpansion, hEvaluation]
  have hcast : (4 : ℂ) / (3 * (Real.pi : ℂ) ^ 2) =
      ((4 / (3 * Real.pi ^ 2) : ℝ) : ℂ) := by push_cast; norm_num
  rw [hcast, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero]
  ring

end Lean360
