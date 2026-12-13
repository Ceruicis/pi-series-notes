import Lean360.PairingRadius
import Mathlib.Analysis.Analytic.Binomial

open scoped NNReal ENNReal

namespace Lean360

noncomputable def risingBinomial (a : ℂ) (n : ℕ) : ℂ := Ring.choose (a + n - 1) n

theorem hasSum_risingBinomial (a x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun n => risingBinomial a n * x ^ n) (1 / (1 - x) ^ a) := by
  have hm : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hx
  simpa [risingBinomial, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hm

theorem summable_norm_risingBinomial (a : ℂ) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    Summable (fun n => ‖risingBinomial a n‖ * r ^ n) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (risingBinomial a)
  have hp : 1 ≤ p.radius := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).r_le
  let rnn : ℝ≥0 := ⟨r, h₀⟩
  have hr : (rnn : ℝ≥0∞) < p.radius := by
    apply lt_of_lt_of_le _ hp
    simpa [rnn] using h₁
  simpa [p, rnn, FormalMultilinearSeries.ofScalars_norm] using p.summable_norm_mul_pow hr

theorem risingBinomial_eq_ascPochhammer (a : ℂ) (n : ℕ) :
    risingBinomial a n = (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) := by
  unfold risingBinomial
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval]
  rw [show a + (n : ℂ) - 1 - n + 1 = a by ring]
  simp [div_eq_mul_inv, mul_comm, smul_eq_mul]

private theorem factorial_half_step (n : ℕ) :
    ((2 * (n + 1) + 4).factorial : ℂ) =
      ((2 * n + 4).factorial : ℂ) * (2 * (n : ℂ) + 5) * (2 * (n : ℂ) + 6) := by
  rw [show 2 * (n + 1) + 4 = (2 * n + 4 + 1) + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

private theorem pochhammer_half (n : ℕ) :
    (ascPochhammer ℂ n).eval (5 / 2) * (4 : ℂ) ^ n * (12 * ((n + 2).factorial : ℂ)) =
      ((2 * n + 4).factorial : ℂ) := by
  induction n with
  | zero => norm_num [Nat.factorial_succ]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ (4 : ℂ) n,
      show n + 1 + 2 = n + 2 + 1 by omega, Nat.factorial_succ, factorial_half_step]
    push_cast
    linear_combination ((2 * (n : ℂ) + 5) * (2 * (n : ℂ) + 6)) * ih

noncomputable def discriminantCoefficient (n : ℕ) : ℂ :=
  ((2 * n + 4).factorial : ℂ) / (12 * (n.factorial : ℂ) * ((n + 2).factorial : ℂ))

theorem risingBinomial_half_eq (n : ℕ) :
    risingBinomial (5 / 2) n * (4 : ℂ) ^ n = discriminantCoefficient n := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs : ((n + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [risingBinomial_eq_ascPochhammer, discriminantCoefficient]
  field_simp [hn, hs]
  linear_combination pochhammer_half n

noncomputable def innerDiscriminant (c a b v : ℂ) : ℂ :=
  let T := 12 - a - b - v
  T * (1 - 4 * c ^ 2 / (a * b * v * T ^ 2)) ^ ((2 : ℂ)⁻¹)

theorem hasSum_innerDiscriminant (c a b v : ℂ)
    (ha : ‖a‖ = 2) (hb : ‖b‖ = 2) (hv : ‖v‖ = 2) (hc : ‖c‖ < 41 / 10) :
    HasSum (fun n : ℕ => discriminantCoefficient n * c ^ (2 * n) /
      ((a * b * v) ^ n * (12 - a - b - v) ^ (2 * n + 5)))
      (1 / innerDiscriminant c a b v ^ 5) := by
  let T := 12 - a - b - v
  let X := 4 * c ^ 2 / (a * b * v * T ^ 2)
  have hX : ‖X‖ < 1 := (norm_innerCorrection_lt_half hc ha hb hv).trans (by norm_num)
  have hT : T ≠ 0 := by
    intro h
    have ht := norm_T_ge ha hb hv
    change 6 ≤ ‖T‖ at ht
    norm_num [h] at ht
  have h5 : ((1 - X) ^ ((2 : ℂ)⁻¹)) ^ (5 : ℕ) = (1 - X) ^ (5 / 2 : ℂ) := by
    rw [← Complex.cpow_mul_nat]
    congr 1
    push_cast
    ring
  have hs := (hasSum_risingBinomial (5 / 2) X hX).mul_left (1 / T ^ 5)
  have hsum : 1 / T ^ 5 * (1 / (1 - X) ^ (5 / 2 : ℂ)) =
      1 / innerDiscriminant c a b v ^ 5 := by
    change _ = 1 / (T * (1 - X) ^ ((2 : ℂ)⁻¹)) ^ (5 : ℕ)
    rw [mul_pow, h5, div_mul_div_comm, one_mul]
  rw [hsum] at hs
  refine hs.congr_fun fun n => ?_
  have hpow : X ^ n = (4 : ℂ) ^ n * c ^ (2 * n) / ((a * b * v) ^ n * T ^ (2 * n)) := by
    simp only [X, div_pow, mul_pow, ← pow_mul]
  change _ / ((a * b * v) ^ n * T ^ (2 * n + 5)) =
    1 / T ^ 5 * (risingBinomial (5 / 2) n * X ^ n)
  rw [hpow, pow_add T, ← risingBinomial_half_eq]
  have hp : (T ^ (2 * n) : ℂ) ≠ 0 := pow_ne_zero _ hT
  have ha₀ : a ≠ 0 := by intro h; norm_num [h] at ha
  have hb₀ : b ≠ 0 := by intro h; norm_num [h] at hb
  have hv₀ : v ≠ 0 := by intro h; norm_num [h] at hv
  field_simp

end Lean360
