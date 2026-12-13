import Lean360.InnerSeries
import Lean360.Certificate
import Lean360.PairingDeformation
import Mathlib.Data.Nat.Choose.Cast

open MeasureTheory

namespace Lean360

private theorem factorial_ne_zero_complex (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem cast_descFactorial_complex {n k : ℕ} (h : k ≤ n) :
    (n.descFactorial k : ℂ) = (n.factorial : ℂ) / ((n - k).factorial : ℂ) := by
  apply (eq_div_iff (factorial_ne_zero_complex _)).2
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

set_option maxHeartbeats 800000 in
theorem innerCoefficient_eq_certificate (l j : ℤ) (k n : ℕ) :
    discriminantCoefficient n * innerPowerIntegral (l - n) (j - n) k (2 * n + 5) =
      ((Certificate.inner l j k n : ℚ) : ℂ) *
        (12 : ℂ) ^ (-5 * (n : ℤ)) * (2 * Real.pi : ℂ) ^ 3 := by
  by_cases h : l ≤ n ∧ j ≤ n ∧ (k : ℤ) ≤ 2 * (n : ℤ) - 2 * l
  · let u := ((n : ℤ) - l).toNat
    let v := ((n : ℤ) - j).toNat
    let e := (-2 * (l - n) - (k : ℤ)).toNat
    let m := e + v
    let d := 4 - 2 * l - j - (k : ℤ)
    have hu : (u : ℤ) = (n : ℤ) - l := Int.toNat_of_nonneg (by omega)
    have hv : (v : ℤ) = (n : ℤ) - j := Int.toNat_of_nonneg (by omega)
    have he : (e : ℤ) = -2 * (l - n) - (k : ℤ) := Int.toNat_of_nonneg (by omega)
    have h₂u : (-2 * (l - (n : ℤ))).toNat = 2 * u := by omega
    have h₂u' : (2 * (n : ℤ) - 2 * l).toNat = 2 * u := by omega
    have hm : (m : ℤ) = (e : ℤ) + v := by simp [m]
    have hk : k ≤ 2 * u := by omega
    have hku : 2 * u - k = e := by omega
    have hn : (5 * (n : ℤ) + d).toNat = 2 * n + 4 + m := by dsimp [d]; omega
    have hN : 2 * n + 5 - 1 + m = 2 * n + 4 + m := by omega
    have hp : (12 : ℂ) ^ (-d - 2 : ℤ) * (12 : ℂ) ^ (-5 * (n : ℤ)) =
        ((12 : ℂ) ^ (2 * n + 5 + m + 1 : ℕ))⁻¹ := by
      rw [← zpow_add₀ (by norm_num : (12 : ℂ) ≠ 0)]
      have hs : -d - 2 + -5 * (n : ℤ) = -((2 * n + 5 + m + 1 : ℕ) : ℤ) := by
        push_cast
        dsimp [d]
        omega
      rw [hs, zpow_neg, zpow_natCast]
    unfold innerPowerIntegral
    rw [if_pos (by omega), Certificate.inner, if_neg (by omega)]
    simp only [show -(l - (n : ℤ)) = (n : ℤ) - l from neg_sub _ _,
      show -(j - (n : ℤ)) = (n : ℤ) - j from neg_sub _ _, Int.toNat_natCast,
      show ((n : ℤ) + 2).toNat = n + 2 by omega]
    change discriminantCoefficient n *
        (innerTBinomial (2 * n + 5) m * (m.choose e : ℂ) *
          (((-2 * (l - (n : ℤ))).toNat.choose u : ℕ) : ℂ) * (2 * Real.pi : ℂ) ^ 3) =
      ((((((5 * (n : ℤ) + d).toNat.factorial * (2 * (n : ℤ) - 2 * l).toNat.descFactorial k : ℕ) : ℚ) /
          ((n.factorial * (n + 2).factorial * v.factorial * u.factorial ^ 2 : ℕ) : ℚ) *
          (12 : ℚ) ^ (-d - 2 : ℤ)) : ℚ) : ℂ) *
        (12 : ℂ) ^ (-5 * (n : ℤ)) * (2 * Real.pi : ℂ) ^ 3
    push_cast
    rw [h₂u, h₂u', hn, innerTBinomial_eq_choose (by omega), hN]
    rw [Nat.cast_choose ℂ (show m ≤ 2 * n + 4 + m by omega),
      Nat.cast_choose ℂ (show e ≤ m by dsimp [m]; omega),
      Nat.cast_choose ℂ (show u ≤ 2 * u by omega), cast_descFactorial_complex hk,
      show 2 * n + 4 + m - m = 2 * n + 4 by omega,
      show m - e = v by dsimp [m]; omega, show 2 * u - u = u by omega, hku]
    have hcombine (x : ℂ) : x * (12 : ℂ) ^ (-d - 2 : ℤ) * (12 : ℂ) ^ (-5 * (n : ℤ)) =
        x * ((12 : ℂ) ^ (2 * n + 5 + m + 1 : ℕ))⁻¹ := by rw [mul_assoc, hp]
    rw [hcombine, discriminantCoefficient, pow_succ (12 : ℂ) (2 * n + 5 + m)]
    field_simp [factorial_ne_zero_complex]
    ring_nf
    let rest := ((4 + n * 2 + m).factorial : ℂ) * ((u * 2).factorial : ℂ) *
      (n.factorial : ℂ)⁻¹ * ((2 + n).factorial : ℂ)⁻¹ *
      (e.factorial : ℂ)⁻¹ * (v.factorial : ℂ)⁻¹ * (u.factorial : ℂ)⁻¹ ^ 2
    calc
      _ = (((4 + n * 2).factorial : ℂ) * ((4 + n * 2).factorial : ℂ)⁻¹) *
        ((m.factorial : ℂ) * (m.factorial : ℂ)⁻¹) * rest := by dsimp [rest]; ring
      _ = _ := by rw [mul_inv_cancel₀ (factorial_ne_zero_complex _),
        mul_inv_cancel₀ (factorial_ne_zero_complex _), one_mul, one_mul]
  · rw [innerPowerIntegral, if_neg (by omega), Certificate.inner, if_pos (by omega)]
    simp

theorem hasSum_inner_factorial (c : ℂ) (hc : ‖c‖ < 41 / 10)
    (l j : ℤ) (k : ℕ) :
    HasSum (fun n : ℕ => ((Certificate.inner l j k n : ℚ) : ℂ) * (c ^ 2 / 12 ^ (5 : ℕ)) ^ n)
      ((∫ x in innerBox, innerAmplitude l j k x /
        innerDiscriminant c (innerA x) (innerB x) (innerV x) ^ 5) / (2 * Real.pi : ℂ) ^ 3) := by
  have hs := (hasSum_integral_inner_discriminant c hc l j k).div_const ((2 * Real.pi : ℂ) ^ 3)
  refine hs.congr_fun fun n => ?_
  have he := innerCoefficient_eq_certificate l j k n
  have hm : (2 * Real.pi : ℂ) ^ 3 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hp : (12 : ℂ) ^ (-5 * (n : ℤ)) = ((12 : ℂ) ^ (5 * n : ℕ))⁻¹ := by
    rw [show -5 * (n : ℤ) = -((5 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  change ((Certificate.inner l j k n : ℚ) : ℂ) * (c ^ 2 / 12 ^ (5 : ℕ)) ^ n =
    (discriminantCoefficient n * c ^ (2 * n) * innerPowerIntegral (l - n) (j - n) k (2 * n + 5)) /
      (2 * Real.pi : ℂ) ^ 3
  rw [mul_right_comm (discriminantCoefficient n), he, hp, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem pairing_Y_eq_innerDiscriminant (β : ℝ) (x : InnerAngles) :
    (angleFunctions outerRadius).Y (Fin.cons β x) =
      innerDiscriminant (circleC (circleMap 0 outerRadius β)) (innerA x) (innerB x) (innerV x) := by
  let θ : Angles := Fin.cons β x
  let q := anglePoint outerRadius θ 0
  let r := anglePoint outerRadius θ 1
  let u := anglePoint outerRadius θ 2
  let v := anglePoint outerRadius θ 3
  let p := pairingData q r u v
  have hq : q = circleMap 0 outerRadius β := by
    simp [q, θ, anglePoint, circleMap_zero, mul_comm Complex.I]
  have hr : r = innerPoint x 0 := by
    simp [r, θ, anglePoint, innerPoint, circleMap_zero, mul_comm Complex.I]
  have hCons (i : Fin 3) : θ i.succ = x i := @Fin.cons_succ 3 (fun _ => ℝ) β x i
  have hu : u = innerPoint x 1 := by
    have hs : θ 2 = x 1 := by rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by decide, hCons]
    simp [u, hs, anglePoint, innerPoint, circleMap_zero, mul_comm Complex.I]
  have hv : v = innerV x := by
    have hs : θ 3 = x 2 := by rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by decide, hCons]
    simp [v, hs, anglePoint, innerV, innerPoint, circleMap_zero, mul_comm Complex.I]
  have hT : p.T = 12 - innerA x - innerB x - innerV x := by
    unfold p
    rw [pairingT_eq_sub q r u v (angle_A_ne_zero θ) (angle_nonzero θ 1), hr, hu, hv]
    rfl
  have hX := pairingCorrection_eq q r u v (angle_nonzero θ 1) (angle_nonzero θ 2)
  change 4 * p.B ^ 2 * p.U / (v * p.T ^ 2) =
    -(4 * circleC q ^ 2 / (firstInner r u * secondInner r u * v * p.T ^ 2)) at hX
  rw [hr, hu, hv, hq] at hX
  change 4 * p.B ^ 2 * p.U / (innerV x * p.T ^ 2) =
    -(4 * circleC (circleMap 0 outerRadius β) ^ 2 / (innerA x * innerB x * innerV x * p.T ^ 2)) at hX
  change pointY p = _
  unfold pointY innerDiscriminant
  change p.T * (1 + 4 * p.B ^ 2 * p.U / (v * p.T ^ 2)) ^ ((2 : ℂ)⁻¹) = _
  rw [hv, hX, hT, ← sub_eq_add_neg]

theorem hasSum_pairing_inner_moment (β : ℝ) (l j : ℤ) (k : ℕ) :
    let C := circleC (circleMap 0 outerRadius β)
    HasSum (fun n : ℕ => ((Certificate.inner l j k n : ℚ) : ℂ) * (C ^ 2 / 12 ^ (5 : ℕ)) ^ n)
      ((∫ x in innerBox, innerAmplitude l j k x /
        (angleFunctions outerRadius).Y (Fin.cons β x) ^ 5) / (2 * Real.pi : ℂ) ^ 3) := by
  let C := circleC (circleMap 0 outerRadius β)
  have hC : ‖C‖ < 41 / 10 := norm_circleC_lt (by
    rw [norm_circleMap_zero, abs_of_pos (zero_lt_one.trans one_lt_outerRadius)])
  simpa only [pairing_Y_eq_innerDiscriminant] using hasSum_inner_factorial C hC l j k

end Lean360
