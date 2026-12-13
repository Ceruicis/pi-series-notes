import Lean360.InnerMoments
import Mathlib.Data.Nat.Choose.Sum

open MeasureTheory Set

namespace Lean360

private theorem continuous_innerPoint (i : Fin 3) : Continuous (fun x => innerPoint x i) := by
  simp only [innerPoint, circleMap_zero]
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const))

theorem continuous_innerA : Continuous innerA :=
  ((continuous_innerPoint 0).pow 2).mul (continuous_innerPoint 1)

theorem continuous_innerB : Continuous innerB :=
  (continuous_innerPoint 1).neg.div (continuous_innerPoint 0) (fun x => innerPoint_ne_zero x 0)

theorem continuous_innerV : Continuous innerV := continuous_innerPoint 2

theorem integrableOn_innerBox {f : InnerAngles → ℂ} (hf : Continuous f) :
    IntegrableOn f innerBox := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ : Fin 3 =>
    isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))).mono_set
  intro x hx i hi
  exact Ioc_subset_Icc_self (hx i hi)

noncomputable def innerBinomialIntegral (l j : ℤ) (k : ℕ) : ℂ :=
  if l ≤ 0 ∧ j = 0 ∧ (k : ℤ) = -2 * l then
    (k.choose (-l).toNat : ℂ) * (2 * Real.pi : ℂ) ^ 3
  else 0

theorem integral_innerBinomial (l j : ℤ) (k : ℕ) :
    (∫ x in innerBox, (innerA x * innerB x) ^ l * innerV x ^ j * (innerA x + innerB x) ^ k) =
      innerBinomialIntegral l j k := by
  let f (m : ℕ) (x : InnerAngles) :=
    (k.choose m : ℂ) * (innerA x ^ (l + (m : ℤ)) * innerB x ^ (l + ((k - m : ℕ) : ℤ)) * innerV x ^ j)
  have hfun (x : InnerAngles) :
      (innerA x * innerB x) ^ l * innerV x ^ j * (innerA x + innerB x) ^ k =
        ∑ m ∈ Finset.range (k + 1), f m x := by
    rw [add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [f, mul_zpow, zpow_add₀ (innerA_ne_zero x), zpow_add₀ (innerB_ne_zero x)]
    simp only [zpow_natCast]
    ring
  have hint (m : ℕ) : IntegrableOn (f m) innerBox := by
    apply integrableOn_innerBox
    exact continuous_const.mul (((continuous_innerA.zpow₀ _ fun x => Or.inl (innerA_ne_zero x)).mul
      (continuous_innerB.zpow₀ _ fun x => Or.inl (innerB_ne_zero x))).mul
      (continuous_innerV.zpow₀ _ fun x => Or.inl (innerV_ne_zero x)))
  simp_rw [hfun]
  rw [integral_finset_sum _ (fun m _ => hint m)]
  have he (m : ℕ) : (∫ x in innerBox, f m x) =
      (k.choose m : ℂ) * (if l + (m : ℤ) = 0 ∧ l + ((k - m : ℕ) : ℤ) = 0 ∧ j = 0 then
        (2 * Real.pi : ℂ) ^ 3 else 0) := by
    calc
      _ = (k.choose m : ℂ) *
          (∫ x in innerBox, innerA x ^ (l + (m : ℤ)) * innerB x ^ (l + ((k - m : ℕ) : ℤ)) *
            innerV x ^ j) := integral_const_mul _ _ (μ := volume.restrict innerBox)
      _ = _ := by rw [integral_innerMonomial]
  simp_rw [he]
  unfold innerBinomialIntegral
  split_ifs with hc
  · have hm : (-l).toNat ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (-l).toNat]
    · rw [if_pos (by omega)]
    · intro m hm' hne
      rw [if_neg (by
        intro hm
        apply hne
        omega), mul_zero]
    · exact fun h => (h hm).elim
  · apply Finset.sum_eq_zero
    intro m hm
    have hmk := Finset.mem_range.mp hm
    rw [if_neg (by omega), mul_zero]

theorem integral_innerTrinomial (l j : ℤ) (k m : ℕ) :
    (∫ x in innerBox, (innerA x * innerB x) ^ l * innerV x ^ j *
      (innerA x + innerB x) ^ k * (innerA x + innerB x + innerV x) ^ m) =
      if j ≤ 0 ∧ -(m : ℤ) ≤ j then
        (m.choose ((m : ℤ) + j).toNat : ℂ) *
          innerBinomialIntegral l 0 (k + ((m : ℤ) + j).toNat)
      else 0 := by
  let f (e : ℕ) (x : InnerAngles) :=
    (m.choose e : ℂ) * ((innerA x * innerB x) ^ l * innerV x ^ (j + ((m - e : ℕ) : ℤ)) *
      (innerA x + innerB x) ^ (k + e))
  have hfun (x : InnerAngles) :
      (innerA x * innerB x) ^ l * innerV x ^ j *
        (innerA x + innerB x) ^ k * (innerA x + innerB x + innerV x) ^ m =
        ∑ e ∈ Finset.range (m + 1), f e x := by
    rw [add_pow (innerA x + innerB x) (innerV x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [f, zpow_add₀ (innerV_ne_zero x), zpow_natCast, pow_add]
    ring
  have hint (e : ℕ) : IntegrableOn (f e) innerBox := by
    apply integrableOn_innerBox
    exact continuous_const.mul ((((continuous_innerA.mul continuous_innerB).zpow₀ _ fun x =>
      Or.inl (mul_ne_zero (innerA_ne_zero x) (innerB_ne_zero x))).mul
      (continuous_innerV.zpow₀ _ fun x => Or.inl (innerV_ne_zero x))).mul
      ((continuous_innerA.add continuous_innerB).pow _))
  simp_rw [hfun]
  rw [integral_finset_sum _ (fun e _ => hint e)]
  have he (e : ℕ) : (∫ x in innerBox, f e x) =
      (m.choose e : ℂ) * innerBinomialIntegral l (j + ((m - e : ℕ) : ℤ)) (k + e) := by
    calc
      _ = (m.choose e : ℂ) *
          (∫ x in innerBox, (innerA x * innerB x) ^ l * innerV x ^ (j + ((m - e : ℕ) : ℤ)) *
            (innerA x + innerB x) ^ (k + e)) := integral_const_mul _ _ (μ := volume.restrict innerBox)
      _ = _ := by rw [integral_innerBinomial]
  simp_rw [he]
  split_ifs with hc
  · have hm : ((m : ℤ) + j).toNat ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((m : ℤ) + j).toNat]
    · rw [show j + ((m - ((m : ℤ) + j).toNat : ℕ) : ℤ) = 0 by omega]
    · intro e hm' hne
      have hs := Finset.mem_range.mp hm'
      rw [innerBinomialIntegral, if_neg (by omega), mul_zero]
    · exact fun hn => (hn hm).elim
  · apply Finset.sum_eq_zero
    intro e hm
    have hs := Finset.mem_range.mp hm
    rw [innerBinomialIntegral, if_neg (by omega), mul_zero]

end Lean360
