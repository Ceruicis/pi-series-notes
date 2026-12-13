import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace Lean360

def weight {R : Type*} [Semiring R] (x : R) : R :=
  2924 * x ^ 3 + 2247 * x ^ 2 + 445 * x + 30

def fiveCoefficient {K : Type*} [DivisionRing K] (n : ℕ) : K :=
  ((5 * n).factorial : K) / (n.factorial : K) ^ 5

noncomputable def term (n : ℕ) : ℝ :=
  ((4 * n).factorial : ℝ) * ((5 * n).factorial : ℝ) /
      (12 ^ (5 * n) * ((2 * n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) ^ 5) *
    (weight (n : ℝ) / (2 * (n : ℝ) + 1))

def Identity : Prop := HasSum term (360 / Real.pi ^ 2)

theorem centralBinom_mul_factorial_sq (n : ℕ) :
    n.centralBinom * n.factorial ^ 2 = (2 * n).factorial := by
  have hsub : 2 * n - n = n := by omega
  have h := Nat.choose_mul_factorial_mul_factorial
    (n := 2 * n) (k := n) (by omega)
  rw [hsub, ← Nat.centralBinom_eq_two_mul_choose, mul_assoc, ← pow_two] at h
  exact h

theorem cast_centralBinom {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n.centralBinom : K) = ((2 * n).factorial : K) / (n.factorial : K) ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).2
  exact_mod_cast centralBinom_mul_factorial_sq n

theorem term_eq_centralBinom (n : ℕ) :
    term n =
      ((2 * n).centralBinom : ℝ) * fiveCoefficient n / 12 ^ (5 * n) *
        (weight (n : ℝ) / (2 * (n : ℝ) + 1)) := by
  rw [cast_centralBinom, show 2 * (2 * n) = 4 * n by omega]
  unfold term fiveCoefficient
  field_simp

theorem term_pos (n : ℕ) : 0 < term n := by
  unfold term weight
  positivity

theorem weight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight x := by
  unfold weight
  positivity

theorem weight_le {x : ℝ} (hx : 0 ≤ x) : weight x ≤ 5646 * (x + 1) ^ 3 := by
  unfold weight
  nlinarith [pow_nonneg hx 3, sq_nonneg x]

private theorem factorial_five_le (n : ℕ) :
    (5 * n).factorial ≤ 5 ^ (5 * n) * n.factorial ^ 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (5 * (n + 1)).factorial = (5 * n).factorial * (5 * n + 1).ascFactorial 5 := by
        rw [Nat.mul_succ 5 n, Nat.factorial_mul_ascFactorial]
      _ ≤ (5 ^ (5 * n) * n.factorial ^ 5) * (5 * n + 5) ^ 5 :=
        Nat.mul_le_mul ih (Nat.ascFactorial_le_pow_add _ _)
      _ = 5 ^ (5 * (n + 1)) * (n + 1).factorial ^ 5 := by
        rw [Nat.mul_succ 5 n, pow_add, Nat.factorial_succ,
          ← Nat.mul_succ 5 n, mul_pow, mul_pow]
        simp only [Nat.succ_eq_add_one]
        ring

theorem fiveCoefficient_nonneg (n : ℕ) : 0 ≤ (fiveCoefficient n : ℝ) := by
  unfold fiveCoefficient
  positivity

theorem fiveCoefficient_le (n : ℕ) : (fiveCoefficient n : ℝ) ≤ 5 ^ (5 * n) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ) ^ 5)).2
  exact_mod_cast factorial_five_le n

noncomputable def rate : ℝ := 3125 / 15552

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem rate_lt_one : rate < 1 := by norm_num [rate]

theorem rate_pow (n : ℕ) :
    (4 : ℝ) ^ (2 * n) * 5 ^ (5 * n) / 12 ^ (5 * n) = rate ^ n := by
  simp only [pow_mul, ← mul_pow, ← div_pow]
  norm_num [rate]

theorem term_le (n : ℕ) :
    term n ≤ 5646 * ((n : ℝ) + 1) ^ 3 * rate ^ n := by
  have hchoose : ((2 * n).centralBinom : ℝ) ≤ 4 ^ (2 * n) := by
    exact_mod_cast Nat.centralBinom_le_four_pow (2 * n)
  have hdenom : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hweight := (div_le_self (weight_nonneg (Nat.cast_nonneg n)) hdenom).trans
    (weight_le (Nat.cast_nonneg n))
  have hw : 0 ≤ weight (n : ℝ) / (2 * (n : ℝ) + 1) :=
    div_nonneg (weight_nonneg (Nat.cast_nonneg n)) (by positivity)
  have hf := fiveCoefficient_le n
  have hf₀ := fiveCoefficient_nonneg n
  rw [term_eq_centralBinom]
  calc
    _ ≤ 4 ^ (2 * n) * 5 ^ (5 * n) / 12 ^ (5 * n) * (5646 * ((n : ℝ) + 1) ^ 3) := by
      gcongr
    _ = _ := by rw [rate_pow, mul_comm]

theorem summable_cubic_mul_geometric {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (c : ℝ) :
    Summable (fun n : ℕ => c * ((n : ℝ) + 1) ^ 3 * r ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3
    (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have hs := ((summable_nat_add_iff 1).2 h).mul_left (c / r)
  apply hs.congr
  intro n
  push_cast
  rw [pow_succ r n]
  field_simp [hr.ne']

theorem summable_term : Summable term :=
  (summable_cubic_mul_geometric rate_pos rate_lt_one 5646).of_nonneg_of_le
    (fun n => (term_pos n).le) term_le

theorem identity_iff_tsum_eq : Identity ↔ (∑' n : ℕ, term n) = 360 / Real.pi ^ 2 := by
  refine ⟨HasSum.tsum_eq, fun h => ?_⟩
  unfold Identity
  rw [← h]
  exact summable_term.hasSum

end Lean360
