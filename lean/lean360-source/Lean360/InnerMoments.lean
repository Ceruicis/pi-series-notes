import Lean360.CircleMoments
import Lean360.PairingRadius

open MeasureTheory Set

namespace Lean360

abbrev InnerAngles := Fin 3 → ℝ

def innerBox : Set InnerAngles := Set.pi univ (fun _ => Ioc (0 : ℝ) (2 * Real.pi))

noncomputable def innerPoint (θ : InnerAngles) (i : Fin 3) : ℂ :=
  circleMap 0 (![1, 2, 2] i) (θ i)

theorem innerPoint_ne_zero (θ : InnerAngles) (i : Fin 3) : innerPoint θ i ≠ 0 := by
  intro hi
  have h := norm_circleMap_zero (![1, 2, 2] i) (θ i)
  change ‖innerPoint θ i‖ = _ at h
  rw [hi, norm_zero] at h
  fin_cases i <;> norm_num at h

noncomputable def innerA (θ : InnerAngles) : ℂ :=
  firstInner (innerPoint θ 0) (innerPoint θ 1)

noncomputable def innerB (θ : InnerAngles) : ℂ :=
  secondInner (innerPoint θ 0) (innerPoint θ 1)

noncomputable def innerV (θ : InnerAngles) : ℂ := innerPoint θ 2

theorem innerA_ne_zero (θ : InnerAngles) : innerA θ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (innerPoint_ne_zero θ 0)) (innerPoint_ne_zero θ 1)

theorem innerB_ne_zero (θ : InnerAngles) : innerB θ ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (innerPoint_ne_zero θ 1)) (innerPoint_ne_zero θ 0)

theorem innerV_ne_zero (θ : InnerAngles) : innerV θ ≠ 0 := innerPoint_ne_zero θ 2

theorem norm_innerPoint_one (θ : InnerAngles) : ‖innerPoint θ 0‖ = 1 := by
  simp [innerPoint, norm_circleMap_zero]

theorem norm_innerPoint_two (θ : InnerAngles) : ‖innerPoint θ 1‖ = 2 := by
  simp [innerPoint, norm_circleMap_zero]

theorem norm_innerA (θ : InnerAngles) : ‖innerA θ‖ = 2 :=
  norm_firstInner _ _ (norm_innerPoint_one θ) (norm_innerPoint_two θ)

theorem norm_innerB (θ : InnerAngles) : ‖innerB θ‖ = 2 :=
  norm_secondInner _ _ (norm_innerPoint_one θ) (norm_innerPoint_two θ)

theorem norm_innerV (θ : InnerAngles) : ‖innerV θ‖ = 2 := by
  simp [innerV, innerPoint, norm_circleMap_zero]

private theorem innerMonomial_eq (p q s : ℤ) (θ : InnerAngles) :
    innerA θ ^ p * innerB θ ^ q * innerV θ ^ s =
      (-1 : ℂ) ^ q * innerPoint θ 0 ^ (2 * p - q) *
         innerPoint θ 1 ^ (p + q) * innerPoint θ 2 ^ s := by
  let r := innerPoint θ 0
  let u := innerPoint θ 1
  have hr : r ≠ 0 := innerPoint_ne_zero θ 0
  have hu : u ≠ 0 := innerPoint_ne_zero θ 1
  change (r ^ 2 * u) ^ p * (-u / r) ^ q * innerPoint θ 2 ^ s = _
  rw [show -u = (-1 : ℂ) * u by simp, mul_zpow, div_zpow, mul_zpow,
    ← zpow_natCast, ← zpow_mul, zpow_sub₀ hr, zpow_add₀ hu]
  simp only [r, u, div_eq_mul_inv]
  ring_nf

theorem integral_innerMonomial (p q s : ℤ) :
    (∫ θ in innerBox, innerA θ ^ p * innerB θ ^ q * innerV θ ^ s) =
      if p = 0 ∧ q = 0 ∧ s = 0 then (2 * Real.pi : ℂ) ^ 3 else 0 := by
  have hprod (θ : InnerAngles) :
      innerA θ ^ p * innerB θ ^ q * innerV θ ^ s =
        (-1 : ℂ) ^ q * ∏ i : Fin 3, circleMap 0 (![1, 2, 2] i) (θ i) ^
          (![2 * p - q, p + q, s] i) := by
    simp [innerMonomial_eq, Fin.prod_univ_succ, innerPoint]
    ring
  simp_rw [hprod]
  have hconst := integral_const_mul ((-1 : ℂ) ^ q)
    (fun θ : InnerAngles => ∏ i : Fin 3, circleMap 0 (![1, 2, 2] i) (θ i) ^
      (![2 * p - q, p + q, s] i)) (μ := volume.restrict innerBox)
  refine hconst.trans ?_
  have hmoment := integral_torus_monomial (![1, 2, 2] : Fin 3 → ℝ)
    (![2 * p - q, p + q, s] : Fin 3 → ℤ)
  refine (congrArg (fun m : ℂ => (-1 : ℂ) ^ q * m) hmoment).trans ?_
  have hzero : (∀ i, (![2 * p - q, p + q, s] : Fin 3 → ℤ) i = 0) ↔
      p = 0 ∧ q = 0 ∧ s = 0 := by
    constructor
    · intro h
      have h₀ : 2 * p - q = 0 := h 0
      have h₁ : p + q = 0 := h 1
      have h₂ : s = 0 := h 2
      omega
    · rintro ⟨rfl, rfl, rfl⟩ i
      fin_cases i <;> rfl
  by_cases h : p = 0 ∧ q = 0 ∧ s = 0
  · rw [if_pos (hzero.mpr h), if_pos h, Fintype.card_fin]
    simp [h.2.1]
  · rw [if_neg (fun hh => h (hzero.mp hh)), if_neg h, mul_zero]

end Lean360
