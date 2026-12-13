import Lean360.PairingDeformation

namespace Lean360

noncomputable def thirdTurn : ℝ := 2 * Real.pi / 3

noncomputable def cubicRoot : ℂ := Complex.exp (Complex.I * (thirdTurn : ℂ))

theorem cubicRoot_cubed : cubicRoot ^ (3 : ℕ) = 1 := by
  unfold cubicRoot
  rw [← Complex.exp_nat_mul]
  have he : ((3 : ℕ) : ℂ) * (Complex.I * (thirdTurn : ℂ)) = 2 * Real.pi * Complex.I := by
    unfold thirdTurn
    push_cast
    ring
  rw [he, Complex.exp_two_pi_mul_I]

theorem cubicRoot_quadratic : cubicRoot ^ 2 + cubicRoot + 1 = 0 := by
  have hne : cubicRoot ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hi := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re, thirdTurn] at hi
    have hp : (k : ℝ) = 1 / 3 := by
      apply (mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity))
      linear_combination -hi
    have hlo : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
    have hhi : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  have hd : (cubicRoot - 1) * (cubicRoot ^ 2 + cubicRoot + 1) = 0 := by
    linear_combination cubicRoot_cubed
  exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)

theorem cubicRoot_pow_cubed (i : ℕ) : (cubicRoot ^ i) ^ (3 : ℕ) = 1 := by
  rw [← pow_mul, Nat.mul_comm i 3, pow_mul, cubicRoot_cubed, one_pow]

noncomputable def pairingShift (swap : Bool) (i : Fin 3) : Angles :=
  ![if swap then Real.pi else 0, (i.val : ℝ) * thirdTurn, (i.val : ℝ) * thirdTurn, 0]

noncomputable def outerTurn (swap : Bool) (q : ℂ) : ℂ := if swap then -q else q

theorem circleA_outerTurn_true (q : ℂ) : circleA (outerTurn true q) = circleB q := by
  simp [outerTurn, circleA, circleB]
  ring

theorem circleB_outerTurn_true (q : ℂ) : circleB (outerTurn true q) = circleA q := by
  simp [outerTurn, circleA, circleB]

theorem circleC_outerTurn (swap : Bool) (q : ℂ) : circleC (outerTurn swap q) = circleC q := by
  cases swap
  · rfl
  · simp [circleC, circleA_outerTurn_true, circleB_outerTurn_true, mul_comm]

private theorem anglePoint_add (x y : Angles) (j : Fin 4) :
    anglePoint outerRadius (x + y) j = anglePoint outerRadius x j *
      Complex.exp (Complex.I * (y j : ℂ)) := by
  simp only [anglePoint, Pi.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

theorem anglePoint_pairingShift (x : Angles) (swap : Bool) (i : Fin 3) :
    let y := x + pairingShift swap i
    anglePoint outerRadius y 0 = outerTurn swap (anglePoint outerRadius x 0) ∧
      anglePoint outerRadius y 1 = anglePoint outerRadius x 1 * cubicRoot ^ i.val ∧
      anglePoint outerRadius y 2 = anglePoint outerRadius x 2 * cubicRoot ^ i.val ∧
      anglePoint outerRadius y 3 = anglePoint outerRadius x 3 := by
  dsimp only
  simp only [anglePoint_add]
  have hz : Complex.exp (Complex.I * ((i.val : ℂ) * (thirdTurn : ℂ))) = cubicRoot ^ i.val := by
    unfold cubicRoot
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hs : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  constructor
  · cases swap <;> simp [pairingShift, outerTurn, hs]
  · simp [pairingShift, hz]

theorem firstInner_mul_secondInner {r u : ℂ} (hr : r ≠ 0) :
    firstInner r u * secondInner r u = -(r * u ^ 2) := by
  unfold firstInner secondInner
  field_simp

theorem firstInner_add_secondInner (r u : ℂ) :
    firstInner r u + secondInner r u = r ^ 2 * u - u / r := by
  simp [firstInner, secondInner, sub_eq_add_neg, neg_div]

theorem firstInner_rotate (r u z : ℂ) (hz : z ^ (3 : ℕ) = 1) :
    firstInner (r * z) (u * z) = firstInner r u := by
  unfold firstInner
  linear_combination r ^ 2 * u * hz

theorem secondInner_rotate (r u z : ℂ) (hr : r ≠ 0) (hz : z ≠ 0) :
    secondInner (r * z) (u * z) = secondInner r u := by
  unfold secondInner
  field_simp

theorem angleY_eq_innerDiscriminant (x : Angles) :
    let q := anglePoint outerRadius x 0
    let r := anglePoint outerRadius x 1
    let u := anglePoint outerRadius x 2
    let v := anglePoint outerRadius x 3
    (angleFunctions outerRadius).Y x =
      innerDiscriminant (circleC q) (firstInner r u) (secondInner r u) v := by
  dsimp only
  let q := anglePoint outerRadius x 0
  let r := anglePoint outerRadius x 1
  let u := anglePoint outerRadius x 2
  let v := anglePoint outerRadius x 3
  let p := pairingData q r u v
  change p.T * (1 + 4 * p.B ^ 2 * p.U / (v * p.T ^ 2)) ^ ((2 : ℂ)⁻¹) = _
  rw [pairingCorrection_eq q r u v (angle_nonzero x 1) (angle_nonzero x 2),
    show p.T = _ from pairingT_eq_sub q r u v (angle_A_ne_zero x) (angle_nonzero x 1),
    ← sub_eq_add_neg]
  rfl

theorem angleY_pairingShift (x : Angles) (swap : Bool) (i : Fin 3) :
    (angleFunctions outerRadius).Y (x + pairingShift swap i) = (angleFunctions outerRadius).Y x := by
  obtain ⟨hq, hr, hu, hv⟩ := anglePoint_pairingShift x swap i
  have hz := cubicRoot_pow_cubed i.val
  have hn : cubicRoot ^ i.val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [angleY_eq_innerDiscriminant, angleY_eq_innerDiscriminant x, hq, hr, hu, hv,
    circleC_outerTurn, firstInner_rotate _ _ _ hz, secondInner_rotate _ _ _ (angle_nonzero x 1) hn]

theorem angle_r_regular (x : Angles) (hx : anglePoint outerRadius x 1 ^ (6 : ℕ) ≠ 1) :
    (angleData outerRadius x).h ≠ 0 ∧
      anglePoint outerRadius x 1 + 1 ≠ 0 ∧
      anglePoint outerRadius x 1 ^ 2 * anglePoint outerRadius x 2 -
        anglePoint outerRadius x 2 / anglePoint outerRadius x 1 ≠ 0 := by
  let r := anglePoint outerRadius x 1
  let u := anglePoint outerRadius x 2
  have hr : r ≠ 0 := angle_nonzero x 1
  have hu : u ≠ 0 := angle_nonzero x 2
  have hne : r ≠ 1 := by intro h; apply hx; change r ^ (6 : ℕ) = 1; simp [h]
  have hadd : r + 1 ≠ 0 := by
    intro h
    exact hx (show r ^ (6 : ℕ) = 1 by rw [eq_neg_of_add_eq_zero_left h]; norm_num)
  have hs : r ^ 2 * u - u / r ≠ 0 := by
    intro h
    have h₁ : r ^ 2 * u = u / r := sub_eq_zero.mp h
    have h₂ : r ^ (3 : ℕ) * u = 1 * u := by
      rw [one_mul, pow_succ, mul_right_comm, (eq_div_iff hr).1 h₁]
    have h₃ := mul_right_cancel₀ hu h₂
    apply hx
    change r ^ (6 : ℕ) = 1
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h₃, one_pow]
  exact ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hu) (angle_A_ne_zero x), hadd, hs⟩

theorem angle_r_regular_shift (x : Angles) (hx : anglePoint outerRadius x 1 ^ (6 : ℕ) ≠ 1)
    (swap : Bool) (i : Fin 3) :
    anglePoint outerRadius (x + pairingShift swap i) 1 ^ (6 : ℕ) ≠ 1 := by
  obtain ⟨_, hr, _, _⟩ := anglePoint_pairingShift x swap i
  have hz := cubicRoot_pow_cubed i.val
  rw [hr, mul_pow, show (cubicRoot ^ i.val) ^ (6 : ℕ) = 1 by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hz, one_pow], mul_one]
  exact hx

end Lean360
