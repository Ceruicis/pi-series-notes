import Lean360.Certificate
import Lean360.PairingDerivatives
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace Lean360

open Certificate

attribute [local instance] continuousSMulRealComplex

noncomputable def valueAt (x : Angles) (p : Laurent) : ℂ :=
  let z := angleData outerRadius x
  evaluateLaurent z.A z.B z.U z.h z.v p

private noncomputable def monomialAt (x : Angles) (e : Exponents) : ℂ :=
  let p := angleData outerRadius x
  monomialValue p.A p.B p.U p.h p.v e

private theorem hasFDerivAt_angle_zpow {f : Angles → ℂ} {x : Angles}
    (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) (k : ℤ) :
    HasFDerivAt (fun y => f y ^ k) (((k : ℂ) * f x ^ (k - 1)) • fderiv ℝ f x) x :=
  (hasDerivAt_zpow k (f x) (.inl hn)).comp_hasFDerivAt x hf.hasFDerivAt

private theorem angle_fderiv_zpow {f : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) (k : ℤ) :
    fderiv ℝ (fun y => f y ^ k) x w = (k : ℂ) * f x ^ (k - 1) * fderiv ℝ f x w :=
  congrArg (fun L : Angles →L[ℝ] ℂ => L w) (hasFDerivAt_angle_zpow hf hn k).fderiv

private theorem angle_monomial_hasFDerivAt (x : Angles) (hx : (angleData outerRadius x).h ≠ 0)
    (e : Exponents) : ∃ L : Angles →L[ℝ] ℂ, HasFDerivAt (fun y => monomialAt y e) L x ∧
      ∀ w, L w =
        (e.1 : ℂ) * monomialAt x (e.1 - 1, e.2) *
            fderiv ℝ (fun y => (angleData outerRadius y).A) x w -
          (e.2.1 : ℂ) * monomialAt x (e.1, e.2.1 - 1, e.2.2) *
            fderiv ℝ (fun y => (angleData outerRadius y).A) x w +
          (e.2.2.1 : ℂ) * monomialAt x (e.1, e.2.1, e.2.2.1 - 1, e.2.2.2) *
            fderiv ℝ (fun y => (angleData outerRadius y).U) x w +
          (e.2.2.2.1 : ℂ) * monomialAt x (e.1, e.2.1, e.2.2.1, e.2.2.2.1 - 1, e.2.2.2.2) *
            fderiv ℝ (fun y => (angleData outerRadius y).h) x w +
          (e.2.2.2.2 : ℂ) * monomialAt x (e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2 - 1) *
            fderiv ℝ (fun y => (angleData outerRadius y).v) x w := by
  rcases e with ⟨a,b,u,h,v⟩
  have ha := hasFDerivAt_angle_zpow (differentiableAt_pairingA x) (angle_A_ne_zero x) a
  have hb := hasFDerivAt_angle_zpow (differentiableAt_pairingB x) (angle_B_ne_zero x) b
  have hu := hasFDerivAt_angle_zpow (differentiableAt_pairingU x) (angle_U_ne_zero x) u
  have hh := hasFDerivAt_angle_zpow (differentiableAt_pairingH x) hx h
  have hv : HasFDerivAt (fun y => (angleData outerRadius y).v ^ v)
      (((v : ℂ) * (angleData outerRadius x).v ^ (v - 1)) •
        fderiv ℝ (fun y => (angleData outerRadius y).v) x) x :=
    hasFDerivAt_angle_zpow (differentiableAt_angle x 3) (angle_nonzero x 3) v
  have hProd := (((ha.mul hb).mul hu).mul hh).mul hv
  refine ⟨_, hProd, ?_⟩
  intro w
  rw [← hProd.fderiv]
  let A (y : Angles) := (angleData outerRadius y).A ^ a
  let B (y : Angles) := (angleData outerRadius y).B ^ b
  let U (y : Angles) := (angleData outerRadius y).U ^ u
  let H (y : Angles) := (angleData outerRadius y).h ^ h
  let V (y : Angles) := (angleData outerRadius y).v ^ v
  change fderiv ℝ (fun y => A y * B y * U y * H y * V y) x w = _
  rw [angle_fderiv_mul (f := fun y => A y * B y * U y * H y) (g := V)
      (((ha.differentiableAt.mul hb.differentiableAt).mul hu.differentiableAt).mul hh.differentiableAt)
      hv.differentiableAt,
    angle_fderiv_mul (f := fun y => A y * B y * U y) (g := H)
      ((ha.differentiableAt.mul hb.differentiableAt).mul hu.differentiableAt) hh.differentiableAt,
    angle_fderiv_mul (f := fun y => A y * B y) (g := U)
      (ha.differentiableAt.mul hb.differentiableAt) hu.differentiableAt,
    angle_fderiv_mul (f := A) (g := B) ha.differentiableAt hb.differentiableAt]
  unfold A B U H V
  rw [angle_fderiv_zpow (differentiableAt_pairingA x) (angle_A_ne_zero x),
    angle_fderiv_zpow (differentiableAt_pairingB x) (angle_B_ne_zero x),
    angle_fderiv_zpow (differentiableAt_pairingU x) (angle_U_ne_zero x),
    angle_fderiv_zpow (differentiableAt_pairingH x) hx,
    angle_fderiv_zpow (f := fun y => (angleData outerRadius y).v)
      (differentiableAt_angle x 3) (angle_nonzero x 3), angle_fderiv_B]
  simp only [monomialAt, monomialValue]
  ring

private theorem valueAt_cons (x : Angles) (t : Exponents × ℤ) (l : List (Exponents × ℤ)) :
    valueAt x ⟨t :: l⟩ = (t.2 : ℂ) * monomialAt x t.1 + valueAt x ⟨l⟩ := rfl

private theorem differentiableAt_valueAt (x : Angles) (hx : (angleData outerRadius x).h ≠ 0)
    (p : Laurent) : DifferentiableAt ℝ (fun y => valueAt y p) x := by
  rcases p with ⟨l⟩
  induction l with
  | nil => exact differentiableAt_const (c := (0 : ℂ))
  | cons t l ih =>
    simp only [valueAt_cons]
    obtain ⟨_, h, _⟩ := angle_monomial_hasFDerivAt x hx t.1
    exact ((differentiableAt_const _).mul h.differentiableAt).add ih

private theorem valueAt_differentiate_cons (x : Angles) (d : Exponents → ℤ × Exponents)
    (t : Exponents × ℤ) (l : List (Exponents × ℤ)) :
    valueAt x (differentiate d ⟨t :: l⟩) =
      ((d t.1).1 : ℂ) * (t.2 : ℂ) * monomialAt x (d t.1).2 + valueAt x (differentiate d ⟨l⟩) := by
  unfold differentiate
  simp only [List.filterMap_cons]
  by_cases ht : (d t.1).1 = 0 <;> simp [ht, valueAt_cons]

theorem fderiv_valueAt (x w : Angles) (hx : (angleData outerRadius x).h ≠ 0) (p : Laurent) :
    fderiv ℝ (fun y => valueAt y p) x w =
      fderiv ℝ (fun y => (angleData outerRadius y).A) x w * valueAt x (partialA p) +
      fderiv ℝ (fun y => (angleData outerRadius y).U) x w * valueAt x (partialU p) +
      fderiv ℝ (fun y => (angleData outerRadius y).h) x w * valueAt x (partialH p) +
      fderiv ℝ (fun y => (angleData outerRadius y).v) x w * valueAt x (partialV p) := by
  rcases p with ⟨l⟩
  induction l with
  | nil =>
    change fderiv ℝ (fun _ => (0 : ℂ)) x w = _
    rw [angle_fderiv_const]
    have ha : valueAt x (partialA ⟨[]⟩) = 0 := by
      change valueAt x (⟨[]⟩ - ⟨[]⟩) = 0
      simp [valueAt, evaluateLaurent_sub, show evaluateLaurent
        (angleData outerRadius x).A (angleData outerRadius x).B (angleData outerRadius x).U
        (angleData outerRadius x).h (angleData outerRadius x).v ⟨[]⟩ = 0 from rfl]
    simp only [ha, show valueAt x (partialU ⟨[]⟩) = 0 from rfl,
      show valueAt x (partialH ⟨[]⟩) = 0 from rfl, show valueAt x (partialV ⟨[]⟩) = 0 from rfl,
      mul_zero, add_zero]
  | cons t l ih =>
    obtain ⟨L, hL, hLapply⟩ := angle_monomial_hasFDerivAt x hx t.1
    simp only [valueAt_cons]
    rw [angle_fderiv_add (f := fun y => (t.2 : ℂ) * monomialAt y t.1)
        (g := fun y => valueAt y ⟨l⟩)
        ((differentiableAt_const _).mul hL.differentiableAt) (differentiableAt_valueAt x hx ⟨l⟩),
      angle_fderiv_mul (f := fun _ => (t.2 : ℂ)) (g := fun y => monomialAt y t.1)
        (differentiableAt_const _) hL.differentiableAt,
      angle_fderiv_const, zero_mul, zero_add, hL.fderiv, hLapply, ih]
    have hA (p : Laurent) : valueAt x (partialA p) =
        valueAt x (differentiate (fun (a,b,u,h,v) => (a,a-1,b,u,h,v)) p) -
        valueAt x (differentiate (fun (a,b,u,h,v) => (b,a,b-1,u,h,v)) p) := by
      simp only [partialA, valueAt, evaluateLaurent_sub]
    rw [hA ⟨t :: l⟩, hA ⟨l⟩]
    simp only [partialU, partialH, partialV, valueAt_differentiate_cons]
    rcases t with ⟨⟨a,b,u,h,v⟩,c⟩
    dsimp only
    ring

end Lean360
