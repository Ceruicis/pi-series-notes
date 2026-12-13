import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

open MeasureTheory Set
open scoped Topology

namespace Lean360

abbrev Coordinates (n : ℕ) := Fin n → ℝ

def coordinateVector {n : ℕ} (i : Fin n) : Coordinates n := Pi.single i 1

abbrev BoxForm (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Coordinates (n + 1) →
    Coordinates (n + 1) [⋀^Fin n]→L[ℝ] V

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def faceForm (ω : BoxForm n V) (i : Fin (n + 1)) (x : Coordinates (n + 1)) : V :=
  (-1 : ℤ) ^ i.val • ω x (i.removeNth coordinateVector)

theorem integral_extDeriv_box {a b : Coordinates (n + 1)} (hab : a ≤ b)
    (ω : BoxForm n V) (hω : ∀ x ∈ Icc a b, DifferentiableAt ℝ ω x)
    (hInt : IntegrableOn (fun x => extDeriv ω x coordinateVector) (Icc a b)) :
    (∫ x in Icc a b, extDeriv ω x coordinateVector) =
      ∑ i : Fin (n + 1),
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            faceForm ω i (i.insertNth (b i) y)) -
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            faceForm ω i (i.insertNth (a i) y)) := by
  classical
  let f := faceForm ω
  let f' (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
      Coordinates (n + 1) →L[ℝ] V :=
    (-1 : ℤ) ^ i.val • (fderiv ℝ ω x).flipAlternating
      (i.removeNth coordinateVector)
  have hD (x : Coordinates (n + 1)) (hx : x ∈ Icc a b) (i : Fin (n + 1)) :
      HasFDerivAt (f i) (f' i x) x := by
    have h := (hω x hx).hasFDerivAt
    have hs := (h.continuousAlternatingMap_apply_const (i.removeNth coordinateVector))
    simpa [f, f', faceForm] using hs.const_smul ((-1 : ℤ) ^ i.val)
  have hderiv (x : Coordinates (n + 1)) (hx : x ∈ Icc a b) :
      extDeriv ω x coordinateVector = ∑ i, f' i x (coordinateVector i) := by
    rw [extDeriv_apply (hω x hx)]
    simp [f', fderiv_continuousAlternatingMap_apply_const (hω x hx)]
  have hInt' : IntegrableOn (fun x => ∑ i, f' i x (coordinateVector i)) (Icc a b) :=
    hInt.congr_fun (fun x hx => hderiv x hx) measurableSet_Icc
  have hdiv :=
    integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅ countable_empty
      (fun i x hx => (hD x hx i).continuousAt.continuousWithinAt)
      (fun x hx i => hD x
        ⟨fun j => (hx.1 j (mem_univ j)).1.le, fun j => (hx.1 j (mem_univ j)).2.le⟩ i)
      hInt'
  rw [← hdiv]
  exact setIntegral_congr_fun measurableSet_Icc hderiv

end Lean360
