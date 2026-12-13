import Lean360.Certificate
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators

open Polynomial

namespace Lean360.Certificate

noncomputable section

private def affine (s : ℚ) (k : ℤ) : Polynomial ℚ := C s * X + C (k : ℚ)

private theorem eval_affine (x s : ℚ) (k : ℤ) :
    (affine s k).eval x = s * x + k := by simp [affine]

private theorem degree_affine (s : ℚ) (k : ℤ) : (affine s k).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)

private def rising (s : ℕ) (a b : ℤ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range (b - a).toNat, affine s (a + (i : ℤ) + 1)

private def falling (s : ℤ) (k : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range k, affine 2 (s - (i : ℤ))

private theorem degree_rising (s : ℕ) (a b : ℤ) :
    (rising s a b).natDegree ≤ (b - a).toNat := by
  unfold rising
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (b - a).toNat) =>
    degree_affine s (a + i + 1))

private theorem degree_falling (s : ℤ) (k : ℕ) :
    (falling s k).natDegree ≤ k := by
  unfold falling
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) =>
    degree_affine 2 (s - i))

private def fact (n : ℤ) : ℚ := n.toNat.factorial

private theorem fact_ne_zero (n : ℤ) : fact n ≠ 0 := by
  unfold fact
  positivity

private theorem eval_rising (N s : ℕ) (a b : ℤ) (ha : 0 ≤ s * (N : ℤ) + a)
    (hab : a ≤ b) :
    (rising s a b).eval (N : ℚ) = fact (s * (N : ℤ) + b) / fact (s * (N : ℤ) + a) := by
  apply (eq_div_iff (fact_ne_zero _)).2
  let base := (s * (N : ℤ) + a).toNat
  let width := (b - a).toNat
  have hb : (s * (N : ℤ) + b).toNat = base + width := by dsimp [base, width]; omega
  rw [fact, fact, hb, ← Nat.factorial_mul_ascFactorial, Nat.cast_mul, mul_comm]
  congr 1
  rw [rising, eval_prod, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [eval_affine]
  have hbase : (base : ℤ) = s * (N : ℤ) + a := Int.toNat_of_nonneg ha
  have hbase' : (base : ℚ) = s * (N : ℚ) + a := by exact_mod_cast hbase
  push_cast
  rw [hbase']
  ring

private theorem eval_falling (N : ℕ) (a : ℤ) (k : ℕ) (h : (k : ℤ) ≤ 2 * (N : ℤ) + a) :
    (falling a k).eval (N : ℚ) = ((2 * (N : ℤ) + a).toNat.descFactorial k : ℚ) := by
  rw [falling, eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [eval_affine, Nat.cast_sub (by omega)]
  have hb : ((2 * (N : ℤ) + a).toNat : ℤ) = 2 * (N : ℤ) + a :=
    Int.toNat_of_nonneg (by omega)
  have hb' : ((2 * (N : ℤ) + a).toNat : ℚ) = 2 * (N : ℚ) + a := by exact_mod_cast hb
  push_cast
  rw [hb']
  ring

private def factorialQuotient (d : ℤ) (denoms : List ℤ) : Polynomial ℚ :=
  rising 5 (-1) d * (denoms.map (fun a => rising 1 a 5)).prod

private theorem degree_factorialQuotient (d : ℤ) (denoms : List ℤ) :
    (factorialQuotient d denoms).natDegree ≤ (d + 1).toNat +
      (denoms.map (fun a => (5 - a).toNat)).sum := by
  have hd (l : List ℤ) :
      (l.map (fun a => rising 1 a 5)).prod.natDegree ≤
        (l.map (fun a => (5 - a).toNat)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simpa only [List.map_cons, List.prod_cons, List.sum_cons] using
        natDegree_mul_le_of_le (degree_rising 1 a 5) ih
  simpa [factorialQuotient, sub_neg_eq_add] using
    natDegree_mul_le_of_le (degree_rising 5 (-1) d) (hd denoms)

private def baseQuotient (N : ℕ) : ℚ :=
  fact (5 * (N : ℤ) - 1) / fact ((N : ℤ) + 5) ^ 5

private def commonFactor (N : ℕ) : ℚ :=
  baseQuotient N * (12 : ℚ) ^ (-5 * (N : ℤ) : ℤ)

private theorem commonFactor_ne_zero (N : ℕ) : commonFactor N ≠ 0 := by
  unfold commonFactor baseQuotient
  exact mul_ne_zero (div_ne_zero (fact_ne_zero _) (pow_ne_zero _ (fact_ne_zero _)))
    (zpow_ne_zero _ (by norm_num))

private theorem eval_factorialQuotient (N : ℕ) (hN : 10 ≤ N) (d : ℤ) (hd : -1 ≤ d)
    (denoms : List ℤ) (hlen : denoms.length = 5)
    (hden : ∀ a ∈ denoms, -(N : ℤ) ≤ a ∧ a ≤ 5) :
    baseQuotient N * (factorialQuotient d denoms).eval (N : ℚ) =
      fact (5 * (N : ℤ) + d) / (denoms.map (fun a => fact ((N : ℤ) + a))).prod := by
  have hprod (l : List ℤ) (hl : ∀ a ∈ l, -(N : ℤ) ≤ a ∧ a ≤ 5) :
      ((l.map (fun a => rising 1 a 5)).prod).eval (N : ℚ) =
        fact ((N : ℤ) + 5) ^ l.length / (l.map (fun a => fact ((N : ℤ) + a))).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      simp only [List.map_cons, List.prod_cons, eval_mul, List.length_cons]
      rw [eval_rising N 1 a 5 (by omega) ha.2, ih (fun x hx => hl x (by simp [hx])),
        div_mul_div_comm, pow_succ]
      simp [mul_comm]
  unfold factorialQuotient
  rw [eval_mul, eval_rising N 5 (-1) d (by omega) hd, hprod denoms hden, hlen]
  unfold baseQuotient
  have hne : (denoms.map (fun a => fact ((N : ℤ) + a))).prod ≠ 0 := by
    apply List.prod_ne_zero
    rintro hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    exact fact_ne_zero _ ha
  simp only [sub_eq_add_neg, Nat.cast_ofNat]
  field_simp [fact_ne_zero, hne]

private def leftPolyTerm (ε : ℤ) : ProjectedExponents × ℤ → Polynomial ℚ
  | ((l, j, k, p), c) =>
    if (ε - p) % 2 = 0 then
      let s := (ε - p) / 2
      let d := 4 - 2 * l - j - k
      C ((c : ℚ) * (12 : ℚ) ^ (-5 * s - d - 2)) *
        (factorialQuotient (5 * s + d) [s, s + 2, s - j, s - l, s - l] *
          falling (2 * s - 2 * l) k.toNat)
    else 0

private theorem degree_leftPolyTerm (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1)
    (t : ProjectedExponents × ℤ) (ht : validExponents t.1) :
    (leftPolyTerm ε t).natDegree ≤ 28 := by
  rcases t with ⟨⟨l, j, k, p⟩, c⟩
  rcases ht with ⟨hl, hl', hj, hj', hk, hk', hp, hp', hd⟩
  simp only [leftPolyTerm]
  split
  next h =>
    set s := (ε - p) / 2
    set d := 4 - 2 * l - j - k
    have hs : s = -(p / 2) := by dsimp [s]; omega
    have hs₀ : -2 ≤ s := by omega
    have hs₁ : s ≤ 2 := by omega
    have hd' : -1 ≤ 5 * s + d := by dsimp [d]; omega
    refine (natDegree_C_mul_le _ _).trans
      ((natDegree_mul_le_of_le (degree_factorialQuotient (5 * s + d) _)
        (degree_falling _ _)).trans ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp [d] at *
    omega
  next _ => simp

private theorem leftContribution_eq (N : ℕ) (hN : 10 ≤ N) (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1)
    (t : ProjectedExponents × ℤ) (ht : validExponents t.1) :
    leftContribution (2 * (N : ℤ) + ε) t =
      commonFactor N * (leftPolyTerm ε t).eval (N : ℚ) := by
  rcases t with ⟨⟨l, j, k, p⟩, c⟩
  rcases ht with ⟨hl, hl', hj, hj', hk, hk', hp, hp', hd⟩
  have hpar : (2 * (N : ℤ) + ε - p) % 2 = (ε - p) % 2 := by omega
  simp only [leftContribution, leftPolyTerm, hpar]
  split
  next h =>
    set s := (ε - p) / 2
    set d := 4 - 2 * l - j - k
    have hs : s = -(p / 2) := by dsimp [s]; omega
    have hs₀ : -2 ≤ s := by omega
    have hs₁ : s ≤ 2 := by omega
    have hshift : (2 * (N : ℤ) + ε - p) / 2 = (N : ℤ) + s := by dsimp [s]; omega
    let n : ℤ := (N : ℤ) + s
    have hn : ¬ (n < 0 ∨ n - l < 0 ∨ n - j < 0 ∨ 2 * n - 2 * l < k) := by
      dsimp [n]
      omega
    rw [hshift, inner, if_neg hn]
    simp only [eval_mul, eval_C]
    have hfact := eval_factorialQuotient N hN (5 * s + d) (by dsimp [d]; omega)
      [s, s + 2, s - j, s - l, s - l] rfl (by simp; omega)
    have hfall := eval_falling N (2 * s - 2 * l) k.toNat (by omega)
    have hfallIndex : 2 * (N : ℤ) + (2 * s - 2 * l) = 2 * n - 2 * l := by dsimp [n]; ring
    rw [hfallIndex] at hfall
    have h12 : (12 : ℚ) ≠ 0 := by norm_num
    symm
    calc
      _ = (c : ℚ) * (baseQuotient N *
            (factorialQuotient (5 * s + d) [s, s + 2, s - j, s - l, s - l]).eval (N : ℚ)) *
            (falling (2 * s - 2 * l) k.toNat).eval (N : ℚ) *
            (12 : ℚ) ^ (-5 * (N : ℤ) + (-5 * s - d - 2)) := by
        rw [commonFactor, zpow_add₀ h12]
        ring
      _ = _ := by
        have htop : 5 * (N : ℤ) + (5 * s + d) = 5 * n + d := by dsimp [n]; ring
        have htwo : (N : ℤ) + (s + 2) = n + 2 := by dsimp [n]; ring
        have hj' : (N : ℤ) + (s - j) = n - j := by dsimp [n]; ring
        have hl' : (N : ℤ) + (s - l) = n - l := by dsimp [n]; ring
        have hpow : -5 * (N : ℤ) + (-5 * s - d - 2) = (-d - 2) + (-5 * n) := by
          dsimp [n]
          ring
        rw [hfact, hfall, htop, hpow, zpow_add₀ h12]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          htwo, hj', hl', fact, Nat.cast_mul, Nat.cast_pow]
        ring
  next _ => simp

private def cubicPoly (h : Cubic) (p : Polynomial ℚ) : Polynomial ℚ :=
  C h.factor * ((C (h.cubic : ℚ) * p + C (h.quadratic : ℚ)) * p ^ 2 +
    C (h.linear : ℚ) * p + C (h.constant : ℚ))

private theorem eval_cubicPoly (h : Cubic) (p : Polynomial ℚ) (x : ℚ) :
    (cubicPoly h p).eval x = h.eval (p.eval x) := by
  simp [cubicPoly, Cubic.eval]

private theorem degree_cubicPoly (h : Cubic) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ 1) : (cubicPoly h p).natDegree ≤ 3 := by
  apply (natDegree_C_mul_le _ _).trans
  have hc : (C (h.cubic : ℚ) * p + C (h.quadratic : ℚ)).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hp) (by simp)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hc (natDegree_pow_le_of_le 2 hp))
      ((natDegree_C_mul_le _ _).trans (hp.trans (by decide)))) (by simp)

private def diagPoly (ε shift : ℤ) (h : Cubic) : Polynomial ℚ :=
  if (ε - shift) % 2 = 0 then
    let s := (ε - shift) / 2
    C ((12 : ℚ) ^ (-5 * s : ℤ)) *
      (factorialQuotient (5 * s) [s, s, s, s, s] * cubicPoly h (affine 1 s))
  else 0

private theorem degree_diagPoly (ε shift : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1)
    (hs : -6 ≤ shift ∧ shift ≤ 1) (h : Cubic) :
    (diagPoly ε shift h).natDegree ≤ 29 := by
  unfold diagPoly
  split
  next hpar =>
    let s := (ε - shift) / 2
    have hs₀ : 0 ≤ s := by dsimp [s]; omega
    have hs₁ : s ≤ 3 := by dsimp [s]; omega
    have hdeg : (factorialQuotient (5 * s) [s, s, s, s, s]).natDegree ≤ 26 := by
      apply (degree_factorialQuotient _ _).trans
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le_of_le hdeg (degree_cubicPoly _ _ (degree_affine _ _)))
  next _ => simp

private theorem diagonalCoeff_eq (N : ℕ) (hN : 10 ≤ N) (ε shift : ℤ)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hshift : -6 ≤ shift ∧ shift ≤ 1) (h : Cubic) :
    diagonalCoeff h (2 * (N : ℤ) + ε - shift) =
      commonFactor N * (diagPoly ε shift h).eval (N : ℚ) := by
  have hpar : (2 * (N : ℤ) + ε - shift) % 2 = (ε - shift) % 2 := by omega
  unfold diagonalCoeff diagPoly
  rw [hpar]
  by_cases hp : (ε - shift) % 2 = 0
  · have hs₀ : 0 ≤ (ε - shift) / 2 := by omega
    have hs₁ : (ε - shift) / 2 ≤ 3 := by omega
    set s := (ε - shift) / 2
    let n : ℤ := (N : ℤ) + s
    have hn : 0 ≤ n := by dsimp [n]; omega
    have he : (2 * (N : ℤ) + ε - shift) / 2 = n := by dsimp [n, s]; omega
    have hNneg : ¬ (2 * (N : ℤ) + ε - shift < 0 ∨ (ε - shift) % 2 ≠ 0) := by omega
    rw [if_neg hNneg, if_pos hp, he]
    simp only [eval_mul, eval_C, eval_cubicPoly, eval_affine, one_mul]
    have ha : (N : ℚ) + (s : ℚ) = (n.toNat : ℚ) := by
      have hcast : (n.toNat : ℤ) = (N : ℤ) + s := Int.toNat_of_nonneg hn
      exact_mod_cast hcast.symm
    rw [ha]
    have hfact := eval_factorialQuotient N hN (5 * s) (by omega) [s, s, s, s, s] rfl
      (by simp; omega)
    have h12 : (12 : ℚ) ≠ 0 := by norm_num
    have hpow : (12 : ℚ) ^ (-5 * (N : ℤ)) * (12 : ℚ) ^ (-5 * s) =
        ((12 : ℚ) ^ (5 * n.toNat : ℕ))⁻¹ := by
      rw [← zpow_add₀ h12,
        show -5 * (N : ℤ) + -5 * s = -((5 * n.toNat : ℕ) : ℤ) by dsimp [n] at *; omega,
        zpow_neg, zpow_natCast]
    symm
    calc
      _ = (baseQuotient N * (factorialQuotient (5 * s) [s, s, s, s, s]).eval (N : ℚ)) *
          ((12 : ℚ) ^ (-5 * (N : ℤ)) * (12 : ℚ) ^ (-5 * s)) * h.eval (n.toNat : ℚ) := by
        unfold commonFactor
        ring
      _ = _ := by
        rw [hfact, hpow, show 5 * (N : ℤ) + 5 * s = (5 * n.toNat : ℕ) by dsimp [n] at *; omega]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          fact, fiveCoefficient, Int.toNat_natCast]
        ring
  · simp [hp]

private def correctionPoly (ε : ℤ) (row : ℤ × Cubic) : Polynomial ℚ :=
  let e := affine 2 ε
  (C 4 * e + C 2) * diagPoly ε row.1 row.2 - e * diagPoly ε (row.1 + 1) row.2

private theorem degree_correctionPoly (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1) (row : ℤ × Cubic)
    (hm : -6 ≤ row.1 ∧ row.1 ≤ 0) : (correctionPoly ε row).natDegree ≤ 30 := by
  unfold correctionPoly
  apply (natDegree_sub_le _ _).trans
  have ha : (affine 2 ε).natDegree ≤ 1 := degree_affine _ _
  refine max_le (natDegree_mul_le_of_le ?_ (degree_diagPoly _ _ hε (by omega) _))
    (natDegree_mul_le_of_le ha (degree_diagPoly _ _ hε (by omega) _))
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ha) (by simp)

private theorem corrector_bounds (row : ℤ × Cubic) (hr : row ∈ correctors) :
    -6 ≤ row.1 ∧ row.1 ≤ 0 := by
  simp only [correctors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

private theorem correction_eq (N : ℕ) (hN : 10 ≤ N) (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1)
    (row : ℤ × Cubic) (hm : -6 ≤ row.1 ∧ row.1 ≤ 0) :
    correction (2 * (N : ℤ) + ε) row =
      commonFactor N * (correctionPoly ε row).eval (N : ℚ) := by
  unfold correction correctionPoly
  rw [show 2 * (N : ℤ) + ε - 1 - row.1 = 2 * (N : ℤ) + ε - (row.1 + 1) by ring,
    diagonalCoeff_eq N hN ε _ hε (by omega), diagonalCoeff_eq N hN ε _ hε (by omega)]
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_affine, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  ring

private theorem degree_map_sum {α : Type*} (l : List α) (p : α → Polynomial ℚ)
    (d : ℕ) (hd : ∀ x ∈ l, (p x).natDegree ≤ d) : (l.map p).sum.natDegree ≤ d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      natDegree_add_le_of_degree_le (hd x (by simp)) (ih (fun y hy => hd y (by simp [hy])))

private theorem eval_map_sum {α : Type*} (l : List α) (p : α → Polynomial ℚ) (x a : ℚ) :
    a * (l.map p).sum.eval x = (l.map fun t => a * (p t).eval x).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [mul_add, ih]

private def leftPoly (ε : ℤ) : Polynomial ℚ := (projectedTerms.map (leftPolyTerm ε)).sum

private def rightPoly (ε : ℤ) : Polynomial ℚ :=
  C (1 / 540 : ℚ) * (C 4 * diagPoly ε 0 mainWeight - diagPoly ε 1 mainWeight) +
    (correctors.map (correctionPoly ε)).sum

private theorem degree_leftPoly (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    (leftPoly ε).natDegree ≤ 30 := by
  have h := degree_map_sum _ _ 28 (fun t ht => degree_leftPolyTerm ε hε t (projected_support.2 t ht))
  exact h.trans (by decide)

private theorem degree_rightPoly (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    (rightPoly ε).natDegree ≤ 30 := by
  unfold rightPoly
  refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ?_)
    (degree_map_sum _ _ _ (fun row hr => degree_correctionPoly ε hε row (corrector_bounds row hr)))
  apply (natDegree_sub_le _ _).trans
  exact max_le
    ((natDegree_C_mul_le _ _).trans ((degree_diagPoly _ _ hε (by decide) _).trans (by decide)))
    ((degree_diagPoly _ _ hε (by decide) _).trans (by decide))

private theorem leftCoeff_eq (N : ℕ) (hN : 10 ≤ N) (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    leftCoeff (2 * (N : ℤ) + ε) = commonFactor N * (leftPoly ε).eval (N : ℚ) := by
  rw [leftCoeff, leftPoly, eval_map_sum]
  exact congrArg List.sum <| List.map_congr_left fun t ht =>
    leftContribution_eq N hN ε hε t (projected_support.2 t ht)

private theorem rightCoeff_eq (N : ℕ) (hN : 10 ≤ N) (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    rightCoeff (2 * (N : ℤ) + ε) = commonFactor N * (rightPoly ε).eval (N : ℚ) := by
  unfold rightCoeff rightPoly
  rw [eval_add, mul_add, eval_map_sum,
    show 2 * (N : ℤ) + ε = 2 * (N : ℤ) + ε - 0 by ring]
  simp only [sub_zero, eval_mul, eval_sub, eval_C]
  congr 1
  · have hzero := diagonalCoeff_eq N hN ε 0 hε (by decide) mainWeight
    rw [sub_zero] at hzero
    rw [hzero, diagonalCoeff_eq N hN ε 1 hε (by decide)]
    ring
  · congr 1
    exact List.map_congr_left fun row hr =>
      correction_eq N hN ε hε row (corrector_bounds row hr)

private theorem low_coefficients (e : ℤ) (h₁ : -6 ≤ e) (h₂ : e ≤ 81) :
    leftCoeff e = rightCoeff e := by
  let i : Fin 88 := ⟨(e + 6).toNat, by omega⟩
  have hi : (i.val : ℤ) - 6 = e := by dsimp [i]; omega
  simpa only [hi] using finite_coefficients i

private theorem poly_eq (ε : ℤ) (hε : 0 ≤ ε ∧ ε ≤ 1) : leftPoly ε = rightPoly ε := by
  let points (i : Fin 31) : ℚ := ((i.val + 10 : ℕ) : ℚ)
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := points)
  · intro a b hab
    have h : a.val + 10 = b.val + 10 := by dsimp [points] at hab; exact_mod_cast hab
    exact Fin.ext (by omega)
  · intro i
    let N := i.val + 10
    have hN : 10 ≤ N := by dsimp [N]; omega
    have h := low_coefficients (2 * (N : ℤ) + ε) (by omega) (by dsimp [N]; omega)
    rw [leftCoeff_eq N hN ε hε, rightCoeff_eq N hN ε hε] at h
    exact mul_left_cancel₀ (commonFactor_ne_zero N) h
  · simpa using (show max (leftPoly ε).natDegree (rightPoly ε).natDegree < 31 from
      (max_le (degree_leftPoly ε hε) (degree_rightPoly ε hε)).trans_lt (by decide))

private theorem coefficients_eq_of_ge (e : ℤ) (he : -6 ≤ e) : leftCoeff e = rightCoeff e := by
  by_cases h : e ≤ 81
  · exact low_coefficients e he h
  · let N := (e / 2).toNat
    let ε := e % 2
    have hN : 10 ≤ N := by dsimp [N]; omega
    have hε : 0 ≤ ε ∧ ε ≤ 1 := by dsimp [ε]; omega
    have he' : e = 2 * (N : ℤ) + ε := by dsimp [N, ε]; omega
    rw [he', leftCoeff_eq N hN ε hε, rightCoeff_eq N hN ε hε, poly_eq ε hε]

private theorem sum_map_zero {α : Type*} (l : List α) (f : α → ℚ)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem diagonalCoeff_of_neg (h : Cubic) (e : ℤ) (he : e < 0) :
    diagonalCoeff h e = 0 := by simp [diagonalCoeff, he]

theorem coefficients_eq (e : ℤ) : leftCoeff e = rightCoeff e := by
  by_cases he : -6 ≤ e
  · exact coefficients_eq_of_ge e he
  have hl : leftCoeff e = 0 := by
    apply sum_map_zero
    rintro ⟨⟨l, j, k, p⟩, c⟩ ht
    have hp := (projected_support.2 _ ht)
    rcases hp with ⟨_, _, _, _, _, _, hp, _, _⟩
    have hn : (e - p) / 2 < 0 := by omega
    simp [leftContribution, inner, hn]
  have hr : rightCoeff e = 0 := by
    unfold rightCoeff
    rw [diagonalCoeff_of_neg _ _ (by omega), diagonalCoeff_of_neg _ _ (by omega)]
    simp only [mul_zero, sub_self, zero_div, zero_add]
    apply sum_map_zero
    intro row hrow
    have hm := corrector_bounds row hrow
    simp [correction, diagonalCoeff_of_neg _ (e - row.1) (by omega),
      diagonalCoeff_of_neg _ (e - 1 - row.1) (by omega)]
  rw [hl, hr]

end

end Lean360.Certificate
