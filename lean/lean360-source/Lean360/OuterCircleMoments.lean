import Lean360.CircleMoments
import Lean360.PairingRadius
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Data.Nat.Choose.Sum

open MeasureTheory Set

namespace Lean360

private theorem circleMap_ne_zero_of_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    circleMap 0 r x ≠ 0 := by
  apply norm_pos_iff.mp
  rwa [norm_circleMap_zero, abs_of_pos hr]

private theorem continuous_circleMap_zero (r : ℝ) : Continuous (circleMap 0 r) := by
  rw [funext (circleMap_zero r)]
  exact continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

private theorem circleC_factor {q : ℂ} (hq : q ≠ 0) :
    circleC q = -(1 - q ^ 2) ^ 2 / q ^ 2 := by
  rw [circleC_eq hq, inv_pow]
  field_simp
  ring

theorem integral_circleC_pow {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (∫ x in Ioc (0 : ℝ) (2 * Real.pi), circleC (circleMap 0 r x) ^ m) =
      (m.centralBinom : ℂ) * (2 * Real.pi : ℂ) := by
  let q := circleMap 0 r
  let a (k : ℕ) : ℂ := (-1 : ℂ) ^ (m + k) * ((2 * m).choose k : ℂ)
  let f (k : ℕ) (x : ℝ) := a k * q x ^ (2 * (k : ℤ) - 2 * m)
  have h (x : ℝ) : circleC (q x) ^ m = ∑ k ∈ Finset.range (2 * m + 1), f k x := by
    have hq : q x ≠ 0 := circleMap_ne_zero_of_pos hr x
    rw [circleC_factor hq, div_pow, neg_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv,
      show 1 - q x ^ (2 : ℕ) = -q x ^ (2 : ℕ) + 1 by ring, add_pow]
    simp only [one_pow, mul_one, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, a, pow_add (-1 : ℂ)]
    rw [zpow_sub₀ hq, show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
    rw [neg_pow (q x ^ 2) k]
    simp only [← pow_mul, q]
    ring
  have hi (k : ℕ) : IntegrableOn (f k) (Ioc 0 (2 * Real.pi)) := by
    have hc := (continuous_circleMap_zero r).zpow₀ (2 * (k : ℤ) - 2 * m)
      (fun x => Or.inl (circleMap_ne_zero_of_pos hr x))
    exact ((continuous_const.mul hc).intervalIntegrable 0 (2 * Real.pi)).1
  change (∫ x in Ioc (0 : ℝ) (2 * Real.pi), circleC (q x) ^ m) = _
  simp_rw [h]
  rw [integral_finset_sum _ (fun k _ => hi k)]
  have hm (k : ℕ) : (∫ x in Ioc (0 : ℝ) (2 * Real.pi), f k x) =
      a k * (if 2 * (k : ℤ) - 2 * m = 0 then (2 * Real.pi : ℂ) else 0) :=
    (integral_const_mul (a k) (fun x => q x ^ (2 * (k : ℤ) - 2 * m))
      (μ := volume.restrict (Ioc 0 (2 * Real.pi)))).trans
      (congrArg (a k * ·) (integral_circleMap_zpow r (2 * (k : ℤ) - 2 * m)))
  simp_rw [hm]
  rw [Finset.sum_eq_single m]
  · rw [if_pos (by omega)]
    have ha : a m = (m.centralBinom : ℂ) := by
      simp [a, ← two_mul, pow_mul, Nat.centralBinom]
    rw [ha]
  · intro k _ hne
    rw [if_neg (by omega), mul_zero]
  · intro hm'
    exact (hm' (Finset.mem_range.mpr (by omega))).elim

theorem integral_circleC_weight {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (∫ x in Ioc (0 : ℝ) (2 * Real.pi),
      (4 - circleC (circleMap 0 r x)) / 2 * circleC (circleMap 0 r x) ^ m) =
      ((m.centralBinom : ℂ) / ((m : ℂ) + 1)) * (2 * Real.pi : ℂ) := by
  let C (x : ℝ) := circleC (circleMap 0 r x)
  have h (x : ℝ) : (4 - C x) / 2 * C x ^ m = 2 * C x ^ m - (1 / 2 : ℂ) * C x ^ (m + 1) := by
    rw [pow_succ]
    ring
  have hC : Continuous C := by
    have hq := continuous_circleMap_zero r
    have hi := hq.inv₀ (circleMap_ne_zero_of_pos hr)
    unfold C circleC circleA circleB
    exact ((continuous_const.add hq).add hi).mul ((continuous_const.sub hq).sub hi)
  have hInt (c : ℂ) (n : ℕ) : IntegrableOn (fun x => c * C x ^ n) (Ioc 0 (2 * Real.pi)) :=
    ((continuous_const.mul (hC.pow n)).intervalIntegrable 0 (2 * Real.pi)).1
  change (∫ x in Ioc (0 : ℝ) (2 * Real.pi), (4 - C x) / 2 * C x ^ m) = _
  simp_rw [h]
  rw [integral_sub (hInt 2 m) (hInt (1 / 2) (m + 1))]
  have hconst (c : ℂ) (n : ℕ) :
      (∫ x in Ioc (0 : ℝ) (2 * Real.pi), c * C x ^ n) = c * (n.centralBinom : ℂ) * (2 * Real.pi : ℂ) :=
    (integral_const_mul c (fun x => C x ^ n) (μ := volume.restrict (Ioc 0 (2 * Real.pi)))).trans
      ((congrArg (c * ·) (integral_circleC_pow hr n)).trans (mul_assoc c _ _).symm)
  rw [hconst, hconst]
  have hcb : ((m + 1 : ℕ) : ℂ) * ((m + 1).centralBinom : ℂ) =
      2 * (2 * (m : ℂ) + 1) * (m.centralBinom : ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  push_cast at hcb
  have hne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hcb' : ((m + 1).centralBinom : ℂ) =
      2 * (2 * (m : ℂ) + 1) * (m.centralBinom : ℂ) / ((m : ℂ) + 1) :=
    (eq_div_iff hne).2 (by rw [mul_comm]; exact hcb)
  rw [hcb']
  field_simp
  ring

theorem integral_circleC_series_term {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ x in Ioc (0 : ℝ) (2 * Real.pi),
      (4 - circleC (circleMap 0 r x)) / 540 *
        (weight (n : ℂ) * fiveCoefficient n) *
        (circleC (circleMap 0 r x) ^ 2 / 12 ^ (5 : ℕ)) ^ n) =
      (2 * Real.pi : ℂ) * (term n : ℂ) / 270 := by
  let C (x : ℝ) := circleC (circleMap 0 r x)
  let c : ℂ := weight (n : ℂ) * fiveCoefficient n / (270 * 12 ^ (5 * n))
  change (∫ x in Ioc (0 : ℝ) (2 * Real.pi),
    (4 - C x) / 540 * (weight (n : ℂ) * fiveCoefficient n) *
      (C x ^ 2 / 12 ^ (5 : ℕ)) ^ n) = _
  have h (x : ℝ) : (4 - C x) / 540 * (weight (n : ℂ) * fiveCoefficient n) *
      (C x ^ 2 / 12 ^ (5 : ℕ)) ^ n = c * ((4 - C x) / 2 * C x ^ (2 * n)) := by
    rw [div_pow, ← pow_mul, ← pow_mul]
    unfold c
    field_simp
    ring
  simp_rw [h]
  calc
    _ = c * (∫ x in Ioc (0 : ℝ) (2 * Real.pi), (4 - C x) / 2 * C x ^ (2 * n)) :=
      integral_const_mul _ _ (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    _ = c * (((2 * n).centralBinom : ℂ) / (((2 * n : ℕ) : ℂ) + 1) * (2 * Real.pi : ℂ)) :=
      congrArg (c * ·) (integral_circleC_weight hr (2 * n))
    _ = _ := by
      rw [term_eq_centralBinom]
      unfold c fiveCoefficient weight
      push_cast
      ring

private noncomputable def expCircle (r : ℝ) (z : ℂ) := (r : ℂ) * Complex.exp (z * Complex.I)

private theorem hasDerivAt_expCircle_zpow (r : ℝ) (k : ℤ) (z : ℂ) :
    HasDerivAt (fun x : ℂ => expCircle r x ^ k)
      ((k : ℂ) * Complex.I * expCircle r z ^ k) z := by
  have he (x : ℂ) : expCircle r x ^ k =
      (r : ℂ) ^ k * Complex.exp (((k : ℂ) * Complex.I) * x) := by
    simp only [expCircle, mul_zpow, ← Complex.exp_int_mul]
    congr 2
    ring
  simp_rw [he]
  have h := (((hasDerivAt_id' z).const_mul ((k : ℂ) * Complex.I)).cexp).const_mul ((r : ℂ) ^ k)
  convert h using 1
  ring

private noncomputable def expCircleC (r : ℝ) (z : ℂ) :=
  2 - expCircle r z ^ (2 : ℤ) - expCircle r z ^ (-2 : ℤ)

private noncomputable def expCircleK (r : ℝ) (z : ℂ) :=
  expCircle r z ^ (-2 : ℤ) - expCircle r z ^ (2 : ℤ)

private theorem hasDerivAt_expCircleC (r : ℝ) (z : ℂ) :
    HasDerivAt (expCircleC r) (2 * Complex.I * expCircleK r z) z := by
  convert (((hasDerivAt_const z (2 : ℂ)).sub (hasDerivAt_expCircle_zpow r 2 z)).sub
    (hasDerivAt_expCircle_zpow r (-2) z)) using 1
  simp only [expCircleK]
  push_cast
  ring

private theorem hasDerivAt_expCircleK (r : ℝ) (z : ℂ) :
    HasDerivAt (expCircleK r) (-2 * Complex.I * (2 - expCircleC r z)) z := by
  convert (hasDerivAt_expCircle_zpow r (-2) z).sub (hasDerivAt_expCircle_zpow r 2 z) using 1
  simp only [expCircleC]
  push_cast
  ring

private theorem expCircleC_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expCircleC r x = circleC (circleMap 0 r x) := by
  rw [circleC_eq (circleMap_ne_zero_of_pos hr x), circleMap_zero]
  simp only [expCircleC, expCircle, zpow_neg, zpow_ofNat, inv_pow]

private theorem expCircleC_ne_zero {r : ℝ} (hr : 1 < r) (x : ℝ) :
    expCircleC r x ≠ 0 := by
  have hp := zero_lt_one.trans hr
  have hq : circleMap 0 r x ≠ 0 := circleMap_ne_zero_of_pos hp x
  rw [expCircleC_eq hp, circleC_factor hq]
  apply div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ?_)) (pow_ne_zero _ hq)
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [norm_pow, norm_circleMap_zero, abs_of_pos hp, norm_one] at hn
  nlinarith

theorem circleC_ne_zero {r : ℝ} (hr : 1 < r) (x : ℝ) :
    circleC (circleMap 0 r x) ≠ 0 := by
  rw [← expCircleC_eq (zero_lt_one.trans hr)]
  exact expCircleC_ne_zero hr x

private theorem expCircleK_sq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expCircleK r x ^ 2 = (expCircleC r x) * (expCircleC r x - 4) := by
  have hn : expCircle r x ≠ 0 := by
    unfold expCircle
    rw [← circleMap_zero]
    exact circleMap_ne_zero_of_pos hr x
  have hmul : expCircle r x ^ (2 : ℤ) * expCircle r x ^ (-2 : ℤ) = 1 := by
    rw [← zpow_add₀ hn]
    norm_num
  unfold expCircleK expCircleC
  linear_combination -4 * hmul

theorem integral_circleC_correction {r : ℝ} (hr : 1 < r) (e : ℤ) :
    (∫ x in Ioc (0 : ℝ) (2 * Real.pi),
      (4 * (e : ℂ) + 2) * circleC (circleMap 0 r x) ^ e -
        ((e : ℂ) + 1) * circleC (circleMap 0 r x) ^ (e + 1)) = 0 := by
  let K (x : ℝ) := expCircleK r x
  let C (x : ℝ) := expCircleC r x
  let f (x : ℝ) := Complex.I / 2 * (K x * C x ^ e)
  let g (x : ℝ) := (4 * (e : ℂ) + 2) * C x ^ e - ((e : ℂ) + 1) * C x ^ (e + 1)
  have hp := zero_lt_one.trans hr
  have hg (x : ℝ) : HasDerivAt f (g x) x := by
    have hC := hasDerivAt_expCircleC r (x : ℂ)
    have hK := hasDerivAt_expCircleK r (x : ℂ)
    have hpow := (hasDerivAt_zpow e (C x) (Or.inl (expCircleC_ne_zero hr x))).comp (x : ℂ) hC
    have hh := ((hK.mul hpow).const_mul (Complex.I / 2)).comp_ofReal (z := x)
    refine hh.congr_deriv ?_
    change Complex.I / 2 * ((-2 * Complex.I * (2 - C x)) * C x ^ e +
      K x * ((e : ℂ) * C x ^ (e - 1) * (2 * Complex.I * K x))) = _
    have hR : Complex.I / 2 * ((-2 * Complex.I * (2 - C x)) * C x ^ e +
        K x * ((e : ℂ) * C x ^ (e - 1) * (2 * Complex.I * K x))) =
        -(e : ℂ) * K x ^ 2 * C x ^ (e - 1) + (2 - C x) * C x ^ e := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hR, expCircleK_sq hp x]
    simp only [g]
    have hn := expCircleC_ne_zero hr x
    rw [zpow_sub₀ hn, zpow_one, zpow_add₀ hn, zpow_one]
    field_simp
    ring
  have hc : Continuous C := by
    unfold C expCircleC expCircle
    have hq : Continuous (fun x : ℝ => (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hn (x : ℝ) : expCircle r x ≠ 0 := by
      unfold expCircle
      rw [← circleMap_zero]
      exact circleMap_ne_zero_of_pos hp x
    exact (continuous_const.sub (hq.zpow₀ _ fun x => Or.inl (hn x))).sub (hq.zpow₀ _ fun x => Or.inl (hn x))
  have hgc : Continuous g :=
    (continuous_const.mul (hc.zpow₀ _ fun x => Or.inl (expCircleC_ne_zero hr x))).sub
      (continuous_const.mul (hc.zpow₀ _ fun x => Or.inl (expCircleC_ne_zero hr x)))
  have he : expCircle r (2 * Real.pi : ℝ) = expCircle r (0 : ℝ) := by
    simp [expCircle]
  simp_rw [← expCircleC_eq hp]
  change (∫ x in Ioc (0 : ℝ) (2 * Real.pi), g x) = 0
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hgc.intervalIntegrable _ _)]
  simp only [f, C, K, expCircleC, expCircleK, he, sub_self]

end Lean360
