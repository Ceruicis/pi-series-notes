import Lean360.OuterAverage
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

open MeasureTheory Set

namespace Lean360

theorem integral_circleMap_zpow (r : ℝ) (k : ℤ) :
    (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (circleMap 0 r θ) ^ k) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le hle]
  by_cases hk : k = 0
  · simp only [hk, zpow_zero, intervalIntegral.integral_const, sub_zero, if_true]
    simpa using (Complex.ofRealCLM.map_smul (2 * Real.pi) (1 : ℝ)).symm
  rw [if_neg hk]
  have hfun (θ : ℝ) :
      circleMap 0 r θ ^ k =
        (r : ℂ) ^ k * Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) := by
    simp only [circleMap, zero_add, mul_zpow, ← Complex.exp_int_mul]
    rw [mul_comm (θ : ℂ) Complex.I, ← mul_assoc]
  have hc : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hperiod :
      Complex.exp (((k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_assoc, mul_comm Complex.I]
    have h : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [Complex.exp_int_mul, h, one_zpow]
  simp_rw [hfun]
  calc
    _ = (r : ℂ) ^ k * (∫ θ in 0..2 * Real.pi, Complex.exp (((k : ℂ) * Complex.I) * θ)) :=
      intervalIntegral.integral_const_mul ((r : ℂ) ^ k)
        (fun θ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)))
    _ = 0 := by rw [integral_exp_mul_complex hc, hperiod]; simp

theorem integral_torus_monomial {ι : Type*} [Fintype ι] (r : ι → ℝ) (k : ι → ℤ) :
    (∫ θ : ι → ℝ in Set.pi univ (fun _ => Ioc (0 : ℝ) (2 * Real.pi)),
      ∏ i, circleMap 0 (r i) (θ i) ^ (k i)) =
      if (∀ i, k i = 0) then (2 * Real.pi : ℂ) ^ Fintype.card ι else 0 := by
  classical
  rw [volume_pi, Measure.restrict_pi_pi]
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : ι => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    (fun i (θ : ℝ) => (circleMap 0 (r i) θ) ^ k i)
  refine hprod.trans ?_
  calc
    _ = ∏ i, if k i = 0 then (2 * Real.pi : ℂ) else 0 :=
      Finset.prod_congr rfl (fun i _ => integral_circleMap_zpow (r i) (k i))
    _ = _ := ?_
  by_cases h : ∀ i, k i = 0
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [if_neg (fun h => hi (h i))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end Lean360
