import Lean360.InnerPolynomialMoments
import Lean360.BinomialExpansion

open MeasureTheory Set

namespace Lean360

private theorem innerBox_subset_compact :
    innerBox ⊆ Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) (2 * Real.pi)) :=
  fun _ hx i hi => Ioc_subset_Icc_self (hx i hi)

private theorem hasSum_innerBox_integral {g : ℕ → InnerAngles → ℂ} {f : InnerAngles → ℂ}
    {bound : ℕ → ℝ} (hb : Summable bound) (hg : ∀ n, Continuous (g n))
    (hbnd : ∀ n x, x ∈ innerBox → ‖g n x‖ ≤ bound n)
    (h : ∀ x, HasSum (fun n => g n x) (f x)) :
    HasSum (fun n => ∫ x in innerBox, g n x) (∫ x in innerBox, f x) := by
  have hmass : volume innerBox < ⊤ := (measure_mono innerBox_subset_compact).trans_lt
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).measure_lt_top
  have hInt (n : ℕ) := integrableOn_innerBox (hg n)
  have hn : Summable (fun n => ∫ x in innerBox, ‖g n x‖) := by
    refine (hb.mul_right (volume.real innerBox)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    have h₁ := norm_setIntegral_le_of_norm_le_const hmass
      (fun x hx => by simpa using hbnd n x hx)
      (f := fun x => ‖g n x‖)
    have h₂ : 0 ≤ ∫ x in innerBox, ‖g n x‖ := integral_nonneg (fun _ => norm_nonneg _)
    rwa [Real.norm_of_nonneg h₂] at h₁
  have hs := hasSum_integral_of_summable_integral_norm hInt hn
  have he (x : InnerAngles) : (∑' n, g n x) = f x := (h x).tsum_eq
  simp_rw [he] at hs
  exact hs

private theorem hasSum_integral_risingBinomial (s : ℂ) (a r : InnerAngles → ℂ)
    (ha : Continuous a) (hr : Continuous r) (hbound : ∀ x, ‖r x‖ ≤ 1 / 2) :
    HasSum (fun n => ∫ x in innerBox, a x * (risingBinomial s n * r x ^ n))
      (∫ x in innerBox, a x * (1 / (1 - r x) ^ s)) := by
  have hcompact := isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc
    (a := (0 : ℝ)) (b := 2 * Real.pi))
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn ha.continuousOn
  have hb : Summable (fun n => B * (‖risingBinomial s n‖ * (1 / 2 : ℝ) ^ n)) :=
    (summable_norm_risingBinomial s (by norm_num) (by norm_num)).mul_left B
  refine hasSum_innerBox_integral (g := fun n x => a x * (risingBinomial s n * r x ^ n))
    hb (fun n => ha.mul (continuous_const.mul (hr.pow n))) ?_ ?_
  · intro n x hx
    have hBx := hB _ (innerBox_subset_compact hx)
    have hB₀ := (norm_nonneg _).trans hBx
    simp only [norm_mul, norm_pow]
    gcongr
    exact hbound x
  · intro x
    exact (hasSum_risingBinomial s (r x) ((hbound x).trans_lt (by norm_num))).mul_left _

private noncomputable def innerSum (x : InnerAngles) : ℂ := innerA x + innerB x + innerV x
noncomputable def innerT (x : InnerAngles) : ℂ := 12 - innerSum x

private theorem continuous_innerSum : Continuous innerSum :=
  (continuous_innerA.add continuous_innerB).add continuous_innerV

private theorem continuous_innerT : Continuous innerT := continuous_const.sub continuous_innerSum

private theorem norm_innerSum_le (x : InnerAngles) : ‖innerSum x‖ ≤ 6 := by
  have h₁ := norm_add_le (innerA x) (innerB x)
  have h₂ := norm_add_le (innerA x + innerB x) (innerV x)
  rw [norm_innerA, norm_innerB] at h₁
  rw [norm_innerV] at h₂
  exact h₂.trans (by linarith)

private theorem innerT_eq (x : InnerAngles) : innerT x = 12 - innerA x - innerB x - innerV x := by
  unfold innerT innerSum
  ring

private theorem innerT_ne_zero (x : InnerAngles) : innerT x ≠ 0 := by
  have ht := norm_T_ge (norm_innerA x) (norm_innerB x) (norm_innerV x)
  rw [← innerT_eq] at ht
  exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 6).trans_le ht)

noncomputable def innerAmplitude (l j : ℤ) (k : ℕ) (x : InnerAngles) : ℂ :=
  (innerA x * innerB x) ^ l * innerV x ^ j * (innerA x + innerB x) ^ k

theorem continuous_innerAmplitude (l j : ℤ) (k : ℕ) :
    Continuous (innerAmplitude l j k) :=
  ((((continuous_innerA.mul continuous_innerB).zpow₀ _ fun x =>
    Or.inl (mul_ne_zero (innerA_ne_zero x) (innerB_ne_zero x))).mul
    (continuous_innerV.zpow₀ _ fun x => Or.inl (innerV_ne_zero x))).mul
    ((continuous_innerA.add continuous_innerB).pow _))

noncomputable def innerTBinomial (s m : ℕ) : ℂ :=
  risingBinomial (s : ℂ) m / 12 ^ (s + m)

theorem innerTBinomial_eq_choose {s : ℕ} (hs : 0 < s) (m : ℕ) :
    innerTBinomial s m = ((s - 1 + m).choose m : ℂ) / 12 ^ (s + m) := by
  unfold innerTBinomial risingBinomial
  rw [← Ring.choose_natCast]
  push_cast [Nat.cast_sub (show 1 ≤ s from hs)]
  ring_nf

private theorem hasSum_integral_innerT (l j : ℤ) (k s : ℕ) :
    HasSum (fun m => innerTBinomial s m * (∫ x in innerBox, innerAmplitude l j k x * innerSum x ^ m))
      (∫ x in innerBox, innerAmplitude l j k x / innerT x ^ s) := by
  have hX (x : InnerAngles) : ‖innerSum x / 12‖ ≤ 1 / 2 := by
    rw [norm_div]
    norm_num
    linarith [norm_innerSum_le x]
  have h := hasSum_integral_risingBinomial (s : ℂ) (fun x => innerAmplitude l j k x / 12 ^ s)
    (fun x => innerSum x / 12) ((continuous_innerAmplitude l j k).div_const _)
    (continuous_innerSum.div_const _) hX
  have hh (x : InnerAngles) : innerAmplitude l j k x / 12 ^ s *
      (1 / (1 - innerSum x / 12) ^ (s : ℂ)) = innerAmplitude l j k x / innerT x ^ s := by
    rw [Complex.cpow_natCast, show 1 - innerSum x / 12 = innerT x / 12 by unfold innerT; ring, div_pow]
    field_simp [innerT_ne_zero x]
  simp_rw [hh] at h
  refine h.congr_fun fun m => ?_
  refine (integral_const_mul (innerTBinomial s m) (fun x => innerAmplitude l j k x * innerSum x ^ m)
    (μ := volume.restrict innerBox)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [innerTBinomial]
  rw [pow_add (12 : ℂ) s m, div_pow]
  ring

noncomputable def innerPowerIntegral (l j : ℤ) (k s : ℕ) : ℂ :=
  if l ≤ 0 ∧ j ≤ 0 ∧ (k : ℤ) ≤ -2 * l then
    let e := (-2 * l - (k : ℤ)).toNat
    let m := e + (-j).toNat
    innerTBinomial s m * (m.choose e : ℂ) *
      (((-2 * l).toNat.choose (-l).toNat : ℕ) : ℂ) * (2 * Real.pi : ℂ) ^ 3
  else 0

theorem integral_innerT_pow (l j : ℤ) (k s : ℕ) :
    (∫ x in innerBox, innerAmplitude l j k x / innerT x ^ s) = innerPowerIntegral l j k s := by
  rw [← (hasSum_integral_innerT l j k s).tsum_eq]
  have h (m : ℕ) : (∫ x in innerBox, innerAmplitude l j k x * innerSum x ^ m) =
      if j ≤ 0 ∧ -(m : ℤ) ≤ j then
        (m.choose ((m : ℤ) + j).toNat : ℂ) *
          innerBinomialIntegral l 0 (k + ((m : ℤ) + j).toNat)
      else 0 := integral_innerTrinomial l j k m
  simp_rw [h]
  unfold innerPowerIntegral
  split_ifs with hl
  · let e := (-2 * l - (k : ℤ)).toNat
    let m := e + (-j).toNat
    rw [tsum_eq_single m]
    · rw [if_pos (by dsimp [m, e]; omega), innerBinomialIntegral]
      rw [show ((m : ℤ) + j).toNat = e by dsimp [m, e]; omega,
        if_pos (by dsimp [e]; omega), show k + e = (-2 * l).toNat by dsimp [e]; omega]
      ring
    · intro n hn
      by_cases h' : j ≤ 0 ∧ -(n : ℤ) ≤ j
      · rw [if_pos h', innerBinomialIntegral, if_neg (by
          intro hh
          apply hn
          dsimp [m, e]
          omega), mul_zero, mul_zero]
      · rw [if_neg h', mul_zero]
  · refine (tsum_congr (g := fun _ => 0) (fun n => ?_)).trans tsum_zero
    by_cases h' : j ≤ 0 ∧ -(n : ℤ) ≤ j
    · rw [if_pos h', innerBinomialIntegral, if_neg (by omega), mul_zero, mul_zero]
    · rw [if_neg h', mul_zero]

private noncomputable def innerCorrection (c : ℂ) (x : InnerAngles) : ℂ :=
  4 * c ^ 2 / (innerA x * innerB x * innerV x * innerT x ^ 2)

private theorem continuous_innerCorrection (c : ℂ) : Continuous (innerCorrection c) :=
  continuous_const.div
    (((continuous_innerA.mul continuous_innerB).mul continuous_innerV).mul (continuous_innerT.pow 2))
    (fun x => mul_ne_zero (mul_ne_zero (mul_ne_zero (innerA_ne_zero x) (innerB_ne_zero x))
      (innerV_ne_zero x)) (pow_ne_zero _ (innerT_ne_zero x)))

theorem hasSum_integral_inner_discriminant (c : ℂ) (hc : ‖c‖ < 41 / 10)
    (l j : ℤ) (k : ℕ) :
    HasSum (fun n : ℕ => discriminantCoefficient n * c ^ (2 * n) *
      innerPowerIntegral (l - n) (j - n) k (2 * n + 5))
      (∫ x in innerBox, innerAmplitude l j k x /
        innerDiscriminant c (innerA x) (innerB x) (innerV x) ^ 5) := by
  have hbound (x : InnerAngles) : ‖innerCorrection c x‖ ≤ 1 / 2 := by
    rw [innerCorrection, innerT_eq]
    exact (norm_innerCorrection_lt_half hc (norm_innerA x) (norm_innerB x) (norm_innerV x)).le
  have ha : Continuous (fun x => innerAmplitude l j k x / innerT x ^ 5) :=
    (continuous_innerAmplitude l j k).div (continuous_innerT.pow 5)
      (fun x => pow_ne_zero _ (innerT_ne_zero x))
  have h := hasSum_integral_risingBinomial (5 / 2) (fun x => innerAmplitude l j k x / innerT x ^ 5)
    (innerCorrection c) ha (continuous_innerCorrection c) hbound
  have hpow (x : InnerAngles) :
      ((1 - innerCorrection c x) ^ ((2 : ℂ)⁻¹)) ^ (5 : ℕ) =
        (1 - innerCorrection c x) ^ (5 / 2 : ℂ) := by
    rw [← Complex.cpow_mul_nat]
    congr 1
    push_cast
    ring
  have htgt (x : InnerAngles) : innerAmplitude l j k x / innerT x ^ 5 *
      (1 / (1 - innerCorrection c x) ^ (5 / 2 : ℂ)) =
        innerAmplitude l j k x / innerDiscriminant c (innerA x) (innerB x) (innerV x) ^ 5 := by
    change _ = innerAmplitude l j k x /
      ((12 - innerA x - innerB x - innerV x) *
        (1 - 4 * c ^ 2 / (innerA x * innerB x * innerV x *
          (12 - innerA x - innerB x - innerV x) ^ 2)) ^ ((2 : ℂ)⁻¹)) ^ (5 : ℕ)
    rw [← innerT_eq]
    change _ = innerAmplitude l j k x /
      (innerT x * (1 - innerCorrection c x) ^ ((2 : ℂ)⁻¹)) ^ (5 : ℕ)
    rw [mul_pow, hpow, div_mul_div_comm, mul_one]
  simp_rw [htgt] at h
  refine h.congr_fun fun n => ?_
  rw [← integral_innerT_pow]
  refine (integral_const_mul (discriminantCoefficient n * c ^ (2 * n))
    (fun x => innerAmplitude (l - n) (j - n) k x / innerT x ^ (2 * n + 5))
      (μ := volume.restrict innerBox)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  have hab := mul_ne_zero (innerA_ne_zero x) (innerB_ne_zero x)
  have hv := innerV_ne_zero x
  have ht := innerT_ne_zero x
  have hX : innerCorrection c x ^ n = (4 : ℂ) ^ n * c ^ (2 * n) /
      ((innerA x * innerB x) ^ n * innerV x ^ n * innerT x ^ (2 * n)) := by
    simp only [innerCorrection, div_pow, mul_pow, ← pow_mul]
  change discriminantCoefficient n * c ^ (2 * n) *
      (innerAmplitude (l - n) (j - n) k x / innerT x ^ (2 * n + 5)) =
    innerAmplitude l j k x / innerT x ^ 5 *
      (risingBinomial (5 / 2) n * innerCorrection c x ^ n)
  rw [hX, ← risingBinomial_half_eq, pow_add (innerT x), innerAmplitude, innerAmplitude,
    zpow_sub₀ hab, zpow_sub₀ hv, zpow_natCast, zpow_natCast]
  field_simp

end Lean360
