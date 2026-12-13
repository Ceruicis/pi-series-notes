import Lean360.Series
import Std.Data.TreeMap.Basic
import Std.Data.TreeMap.Lemmas

namespace Lean360.Certificate

open Std
open scoped BigOperators

attribute [local instance] lexOrd

private def collect {α : Type} [Ord α] (terms : List (α × ℤ)) : List (α × ℤ) :=
  let coefficients := terms.foldl
    (fun (m : Std.TreeMap α ℤ) (i, c) => m.insert i (m.getD i 0 + c)) ∅
  coefficients.toList.filter (fun (_, c) => c != 0)

private def evaluateTerms {α K : Type} [CommRing K] (value : α → K)
    (terms : List (α × ℤ)) : K :=
  (terms.map fun (i, c) => (c : K) * value i).sum

private theorem evaluateTerms_congr_perm {α K : Type} [CommRing K] (value : α → K)
    {l₁ l₂ : List (α × ℤ)} (h : l₁.Perm l₂) :
    evaluateTerms value l₁ = evaluateTerms value l₂ :=
  (h.map _).sum_eq

private theorem evaluateTerms_filter_ne_zero {α K : Type} [CommRing K] (value : α → K)
    (terms : List (α × ℤ)) :
    evaluateTerms value (terms.filter fun (_, c) => c != 0) = evaluateTerms value terms := by
  induction terms with
  | nil => rfl
  | cons a terms ih =>
    rcases a with ⟨i, c⟩
    by_cases h : c = 0
    · simpa [evaluateTerms, h] using ih
    · simpa [evaluateTerms, h] using congrArg (fun z => (c : K) * value i + z) ih

private theorem evaluateTerms_insert {α K : Type} [Ord α] [DecidableEq α] [CommRing K]
    [TransCmp (compare : α → α → Ordering)] [LawfulEqOrd α]
    (value : α → K) (m : Std.TreeMap α ℤ) (i : α) (c : ℤ) :
    evaluateTerms value (m.insert i (m.getD i 0 + c)).toList =
      evaluateTerms value m.toList + (c : K) * value i := by
  let k := m.getD i 0
  have hperm := Std.TreeMap.toList_insert_perm (t := m) (k := i) (v := k + c)
  rw [evaluateTerms_congr_perm value hperm]
  change evaluateTerms value ((i, k + c) :: m.toList.filter (¬i == ·.1)) = _
  cases h : m[i]? with
  | none =>
    have h₀ : k = 0 := by unfold k; rw [Std.TreeMap.getD_eq_getD_getElem?, h]; rfl
    have h₁ : m.toList.filter (¬i == ·.1) = m.toList := List.filter_eq_self.mpr (by
      rintro ⟨j, v⟩ hj
      have hs := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hj
      have hne : i ≠ j := by intro hi; subst j; rw [h] at hs; cases hs
      simpa using hne)
    rw [h₁]
    simp [evaluateTerms, h₀, add_comm]
  | some v =>
    have hk : k = v := by unfold k; rw [Std.TreeMap.getD_eq_getD_getElem?, h]; rfl
    have hmem : (i, v) ∈ m.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
    have hnd : m.toList.Nodup := by
      apply (Std.TreeMap.distinct_keys_toList (t := m)).imp
      rintro a b hn rfl
      exact hn compare_self
    have hf : m.toList.filter (¬i == ·.1) = m.toList.erase (i, v) := by
      rw [hnd.erase_eq_filter]
      apply List.filter_congr
      rintro ⟨j, w⟩ hj
      by_cases hi : i = j
      · subst j
        have hw := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hj
        rw [h] at hw
        obtain rfl := Option.some.inj hw
        simp
      · simp [hi, Ne.symm hi]
    rw [hf, evaluateTerms_congr_perm value (List.perm_cons_erase hmem)]
    simp [evaluateTerms, hk]
    ring

private theorem evaluateTerms_collect {α K : Type} [Ord α] [DecidableEq α] [CommRing K]
    [TransCmp (compare : α → α → Ordering)] [LawfulEqOrd α]
    (value : α → K) (terms : List (α × ℤ)) :
    evaluateTerms value (collect terms) = evaluateTerms value terms := by
  unfold collect
  rw [evaluateTerms_filter_ne_zero]
  let step (m : Std.TreeMap α ℤ) (a : α × ℤ) := m.insert a.1 (m.getD a.1 0 + a.2)
  have hf (l : List (α × ℤ)) (m : Std.TreeMap α ℤ) :
      evaluateTerms value (l.foldl step m).toList =
        evaluateTerms value m.toList + evaluateTerms value l := by
    induction l generalizing m with
    | nil => simp [evaluateTerms]
    | cons a l ih =>
      rcases a with ⟨i, c⟩
      rw [List.foldl_cons, ih, show step m (i, c) = m.insert i (m.getD i 0 + c) from rfl,
        evaluateTerms_insert]
      simp [evaluateTerms, add_assoc]
  have he : (∅ : Std.TreeMap α ℤ).toList = [] := rfl
  exact (hf terms ∅).trans (by simp [he, evaluateTerms])

abbrev Exponents := ℤ × ℤ × ℤ × ℤ × ℤ

structure Laurent where
  terms : List (Exponents × ℤ)

private def monomial (a b u h v : ℤ) : Laurent := ⟨[((a, b, u, h, v), 1)]⟩

private instance (n : ℕ) : OfNat Laurent n :=
  ⟨⟨[((0, 0, 0, 0, 0), n)]⟩⟩

private instance : Add Laurent :=
  ⟨fun f g => ⟨collect (f.terms ++ g.terms)⟩⟩

private instance : Neg Laurent :=
  ⟨fun f => ⟨f.terms.map (fun (i, c) => (i, -c))⟩⟩

private instance : Sub Laurent := ⟨fun f g => f + -g⟩

private instance : Mul Laurent where
  mul f g := ⟨collect <| f.terms.flatMap fun ((a, b, u, h, v), c) =>
    g.terms.map fun ((a', b', u', h', v'), c') =>
      ((a + a', b + b', u + u', h + h', v + v'), c * c')⟩

private def naturalPower (f : Laurent) : ℕ → Laurent
  | 0 => 1
  | n + 1 => naturalPower f n * f

private instance : Pow Laurent ℕ := ⟨naturalPower⟩

def monomialValue {K : Type} [Field K] (A B U h v : K) (e : Exponents) : K :=
  A ^ e.1 * B ^ e.2.1 * U ^ e.2.2.1 * h ^ e.2.2.2.1 * v ^ e.2.2.2.2

def evaluateLaurent {K : Type} [Field K] (A B U h v : K) (p : Laurent) : K :=
  evaluateTerms (monomialValue A B U h v) p.terms

private theorem evaluateLaurent_monomial {K : Type} [Field K] (A B U h v : K)
    (a b u x y : ℤ) :
    evaluateLaurent A B U h v (monomial a b u x y) = A ^ a * B ^ b * U ^ u * h ^ x * v ^ y := by
  simp [evaluateLaurent, evaluateTerms, monomial, monomialValue]

private theorem evaluateLaurent_nat {K : Type} [Field K] (A B U h v : K) (n : ℕ) :
    evaluateLaurent A B U h v (OfNat.ofNat n : Laurent) = (n : K) := by
  change ((n : ℤ) : K) * (A ^ (0 : ℤ) * B ^ (0 : ℤ) * U ^ (0 : ℤ) * h ^ (0 : ℤ) * v ^ (0 : ℤ)) +
    0 = (n : K)
  simp

private theorem evaluateLaurent_add {K : Type} [Field K] (A B U h v : K) (p q : Laurent) :
    evaluateLaurent A B U h v (p + q) = evaluateLaurent A B U h v p + evaluateLaurent A B U h v q := by
  change evaluateTerms _ (collect (p.terms ++ q.terms)) = _
  rw [evaluateTerms_collect]
  simp [evaluateLaurent, evaluateTerms]

private theorem evaluateLaurent_neg {K : Type} [Field K] (A B U h v : K) (p : Laurent) :
    evaluateLaurent A B U h v (-p) = -evaluateLaurent A B U h v p := by
  unfold evaluateLaurent evaluateTerms
  change (List.map _ (p.terms.map (fun (i, c) => (i, -c)))).sum = _
  simp only [List.map_map, Function.comp_def, Int.cast_neg, neg_mul]
  generalize p.terms = ts
  induction ts with
  | nil => simp
  | cons a as ih => simp [ih, add_comm]

theorem evaluateLaurent_sub {K : Type} [Field K] (A B U h v : K) (p q : Laurent) :
    evaluateLaurent A B U h v (p - q) = evaluateLaurent A B U h v p - evaluateLaurent A B U h v q := by
  change evaluateLaurent _ _ _ _ _ (p + -q) = _
  rw [evaluateLaurent_add, evaluateLaurent_neg, sub_eq_add_neg]

private theorem evaluateLaurent_mul {K : Type} [Field K] {A B U h v : K}
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : U ≠ 0) (hh : h ≠ 0) (hv : v ≠ 0) (p q : Laurent) :
    evaluateLaurent A B U h v (p * q) = evaluateLaurent A B U h v p * evaluateLaurent A B U h v q := by
  unfold evaluateLaurent
  let val := monomialValue A B U h v
  let prod (s : Exponents × ℤ) (t : Exponents × ℤ) : Exponents × ℤ :=
    ((s.1.1 + t.1.1, s.1.2.1 + t.1.2.1, s.1.2.2.1 + t.1.2.2.1,
      s.1.2.2.2.1 + t.1.2.2.2.1, s.1.2.2.2.2 + t.1.2.2.2.2), s.2 * t.2)
  change evaluateTerms val (collect (p.terms.flatMap fun s => q.terms.map (prod s))) =
    evaluateTerms val p.terms * evaluateTerms val q.terms
  rw [evaluateTerms_collect]
  have term_eval (s t : Exponents × ℤ) : ((prod s t).2 : K) * val (prod s t).1 =
      ((s.2 : K) * val s.1) * ((t.2 : K) * val t.1) := by
    simp only [prod, val, monomialValue, Int.cast_mul, zpow_add₀ ha, zpow_add₀ hb,
      zpow_add₀ hu, zpow_add₀ hh, zpow_add₀ hv]
    ring
  have hmap (s : Exponents × ℤ) (t : List (Exponents × ℤ)) :
      evaluateTerms val (t.map (prod s)) = ((s.2 : K) * val s.1) * evaluateTerms val t := by
    induction t with
    | nil => simp [evaluateTerms]
    | cons a l ih =>
      change ((prod s a).2 : K) * val (prod s a).1 + evaluateTerms val (l.map (prod s)) =
        ((s.2 : K) * val s.1) * (((a.2 : K) * val a.1) + evaluateTerms val l)
      rw [term_eval, ih, mul_add]
  let l := p.terms
  change evaluateTerms val (l.flatMap fun s => q.terms.map (prod s)) =
    evaluateTerms val l * evaluateTerms val q.terms
  induction l with
  | nil => simp [evaluateTerms]
  | cons s l ih =>
    rw [List.flatMap_cons]
    have h : evaluateTerms val (q.terms.map (prod s) ++ l.flatMap (fun s => q.terms.map (prod s))) =
        evaluateTerms val (q.terms.map (prod s)) + evaluateTerms val (l.flatMap fun s => q.terms.map (prod s)) := by
      simp [evaluateTerms]
    rw [h, hmap, ih]
    change _ = (((s.2 : K) * val s.1) + evaluateTerms val l) * evaluateTerms val q.terms
    rw [add_mul]

private theorem evaluateLaurent_pow {K : Type} [Field K] {A B U h v : K}
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : U ≠ 0) (hh : h ≠ 0) (hv : v ≠ 0) (p : Laurent) (n : ℕ) :
    evaluateLaurent A B U h v (p ^ n) = (evaluateLaurent A B U h v p) ^ n := by
  induction n with
  | zero => rw [show p ^ (0 : ℕ) = 1 from rfl, evaluateLaurent_nat, Nat.cast_one, pow_zero]
  | succ n ih =>
    change evaluateLaurent A B U h v (p ^ n * p) = _
    rw [evaluateLaurent_mul ha hb hu hh hv, ih, pow_succ]

def differentiate (diff : Exponents → ℤ × Exponents) (p : Laurent) : Laurent :=
  ⟨p.terms.filterMap fun (i, c) =>
    let (k, j) := diff i
    if k = 0 then none else some (j, k * c)⟩

def partialA (p : Laurent) : Laurent :=
  differentiate (fun (a, b, u, h, v) => (a, a - 1, b, u, h, v)) p -
    differentiate (fun (a, b, u, h, v) => (b, a, b - 1, u, h, v)) p

def partialU : Laurent → Laurent :=
  differentiate (fun (a, b, u, h, v) => (u, a, b, u - 1, h, v))

def partialH : Laurent → Laurent :=
  differentiate (fun (a, b, u, h, v) => (h, a, b, u, h - 1, v))

def partialV : Laurent → Laurent :=
  differentiate (fun (a, b, u, h, v) => (v, a, b, u, h, v - 1))

private def derivativeColumn (p : Laurent) : Laurent × Laurent × Laurent :=
  (partialA p, partialU p, partialV p)

private def det3 : (Laurent × Laurent × Laurent) → (Laurent × Laurent × Laurent) →
    (Laurent × Laurent × Laurent) → Laurent
  | (a, d, g), (b, e, h), (c, f, i) =>
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

private def A := monomial 1 0 0 0 0
private def B := monomial 0 1 0 0 0
private def U := monomial 0 0 1 0 0
private def H := monomial 0 0 0 1 0
private def V := monomial 0 0 0 0 1
private def T : Laurent := 12 - A * (3 * H + U * H ^ 3) - V
private def J : Laurent := B - A * U - V
private def sigma : Laurent := H ^ 2 + 4 * monomial 0 0 (-1) 0 0
def polyG : Laurent := A * U ^ 2 + (B + U) * V
def polyM : Laurent :=
  -A * (3 + U * (H ^ 2 + H + 1)) * (T + J + 2 * B) +
    B * monomial (-1) 0 0 0 0 * J ^ 2 * (H + 1)
def polyN : Laurent := 4 + 4 * (B - V) ^ 2 * monomial (-1) 0 (-1) 0 (-1)

private def determinant : Laurent :=
  let firstColumn := (-(1 + U) * sigma - 2 * J * sigma * monomial (-1) (-1) 0 0 0,
    -A * sigma - 2 * J * monomial 0 0 (-2) 0 0, -sigma)
  let dm := derivativeColumn polyM
  let dn := derivativeColumn polyN
  let dg := derivativeColumn polyG
  (-B) * U * V * (J * sigma * det3 dm dn dg - 2 * polyM * det3 firstColumn dn dg +
    2 * polyN * det3 firstColumn dm dg)

private def tracePower : ℕ → List ((ℤ × ℤ) × ℤ)
  | 0 => [((0, 0), 1)]
  | 1 => []
  | 2 => [((-1, 0), -2)]
  | n + 3 => collect <|
    (tracePower n).map (fun ((i, k), c) => ((i - 1, k + 1), c)) ++
    (tracePower (n + 1)).map (fun ((i, k), c) => ((i - 1, k), -3 * c))

private def symmetricPower : ℕ → List (ℤ × ℤ)
  | 0 => [(0, 1)]
  | 1 => [(0, 2)]
  | n + 2 => collect <|
    (symmetricPower (n + 1)).map (fun (d, c) => (d, 4 * c)) ++
    (symmetricPower n).map (fun (d, c) => (d + 1, -c))

private theorem evaluateTerms_append {α K : Type} [CommRing K] (value : α → K)
    (l₁ l₂ : List (α × ℤ)) :
    evaluateTerms value (l₁ ++ l₂) = evaluateTerms value l₁ + evaluateTerms value l₂ := by
  simp [evaluateTerms]

private theorem evaluateTerms_map_factor {α β K : Type} [CommRing K]
    (value : α → K) (value' : β → K) (step : α → β) (c : ℤ) (v : K)
    (h : ∀ a, value' (step a) = v * value a) (terms : List (α × ℤ)) :
    evaluateTerms value' (terms.map (fun (a, a') => (step a, c * a'))) =
      (c : K) * v * evaluateTerms value terms := by
  induction terms with
  | nil => simp [evaluateTerms]
  | cons a ts ih =>
    rcases a with ⟨i, j⟩
    simp [evaluateTerms, h, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem evaluate_tracePower {K : Type} [Field K] [CharZero K]
    (U w : K) (hs : Fin 3 → K) (hn : U ≠ 0) (hw : w ≠ 0)
    (h0 : ∀ i, U * hs i ^ 3 + 3 * hs i = w)
    (h1 : (∑ i, hs i) = 0) (h2 : (∑ i, hs i ^ 2) = -6 / U) (n : ℕ) :
    evaluateTerms (fun (i, j) => U ^ i * w ^ j) (tracePower n) =
      (∑ i, hs i ^ n) / 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [evaluateTerms, tracePower]
    | 1 => simp [evaluateTerms, tracePower, h1]
    | 2 =>
      rw [h2]
      simp only [tracePower, evaluateTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        zpow_neg, zpow_one, zpow_zero, mul_one, add_zero]
      push_cast
      ring
    | n + 3 =>
      let value (a : ℤ × ℤ) := U ^ a.1 * w ^ a.2
      change evaluateTerms value (tracePower (n + 3)) = _
      have ha : ∀ a : ℤ × ℤ, value (a.1 - 1, a.2 + 1) = (w / U) * value a := by
        intro a
        simp only [value, zpow_sub₀ hn, zpow_add₀ hw, zpow_one, div_eq_mul_inv]
        ring
      have hb : ∀ a : ℤ × ℤ, value (a.1 - 1, a.2) = (1 / U) * value a := by
        intro a
        simp only [value, zpow_sub₀ hn, zpow_one, div_eq_mul_inv, one_mul]
        ring
      rw [tracePower, evaluateTerms_collect, evaluateTerms_append]
      rw [show evaluateTerms value ((tracePower n).map (fun ((i,k), c) => ((i - 1,k + 1), c))) =
        1 * (w / U) * evaluateTerms value (tracePower n) from by
          simpa only [one_mul, Int.cast_one] using
            evaluateTerms_map_factor value value (fun a => (a.1 - 1, a.2 + 1)) 1 _ ha (tracePower n)]
      rw [show evaluateTerms value ((tracePower (n + 1)).map (fun ((i,k), c) => ((i - 1,k), -3 * c))) =
        (-3) * (1 / U) * evaluateTerms value (tracePower (n + 1)) from by
          simpa only [Int.cast_neg, Int.cast_ofNat] using
            evaluateTerms_map_factor value value (fun a => (a.1 - 1, a.2)) (-3) _ hb (tracePower (n + 1))]
      rw [show evaluateTerms value (tracePower n) = (∑ i, hs i ^ n) / 3 from ih n (by omega),
        show evaluateTerms value (tracePower (n + 1)) = (∑ i, hs i ^ (n + 1)) / 3 from ih (n + 1) (by omega)]
      have hm (i : Fin 3) : U * hs i ^ (n + 3) = w * hs i ^ n - 3 * hs i ^ (n + 1) := by
        rw [pow_add (hs i) n 3, pow_succ (hs i) n]
        linear_combination hs i ^ n * (h0 i)
      have hsum : U * (∑ i, hs i ^ (n + 3)) = w * (∑ i, hs i ^ n) - 3 * (∑ i, hs i ^ (n + 1)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, hm]
      field_simp
      linear_combination -hsum

private theorem evaluate_symmetricPower {K : Type} [Field K] [CharZero K]
    {A B : K} (hAB : A + B = 4) (hC : A * B ≠ 0) (n : ℕ) :
    evaluateTerms (fun m => (A * B) ^ m) (symmetricPower n) = (A ^ n + B ^ n) / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [symmetricPower, evaluateTerms]
    | 1 =>
      rw [pow_one, pow_one, hAB]
      norm_num [symmetricPower, evaluateTerms]
    | n + 2 =>
      let value (d : ℤ) := (A * B) ^ d
      change evaluateTerms value (symmetricPower (n + 2)) = _
      rw [symmetricPower, evaluateTerms_collect, evaluateTerms_append]
      rw [show evaluateTerms value ((symmetricPower (n + 1)).map (fun (d,c) => (d,4*c))) =
        (4 : K) * 1 * evaluateTerms value (symmetricPower (n + 1)) from by
          simpa only [id, Int.cast_ofNat] using
            evaluateTerms_map_factor value value id 4 1 (fun _ => (one_mul _).symm) (symmetricPower (n + 1))]
      rw [show evaluateTerms value ((symmetricPower n).map (fun (d,c) => (d + 1,-c))) =
        (-1 : K) * (A * B) * evaluateTerms value (symmetricPower n) from by
          simpa only [neg_one_mul, Int.cast_neg, Int.cast_one] using
            evaluateTerms_map_factor value value (· + 1) (-1) (A * B)
              (fun d => by dsimp [value]; rw [zpow_add₀ hC, zpow_one, mul_comm]) (symmetricPower n)]
      rw [show evaluateTerms value (symmetricPower (n + 1)) = (A ^ (n + 1) + B ^ (n + 1)) / 2
        from ih (n + 1) (by omega), show evaluateTerms value (symmetricPower n) =
          (A ^ n + B ^ n) / 2 from ih n (by omega)]
      rw [pow_add _ n 2, pow_add _ n 2, pow_succ A n, pow_succ B n]
      linear_combination -(A ^ n * A + B ^ n * B) * hAB / 2

private def rotatedH {K : Type} [Field K] (A r u ζ : K) (i : Fin 3) : K :=
  (r * ζ ^ i.val - 1) * (u * ζ ^ i.val) / A

theorem evaluate_tracePower_rotations {K : Type} [Field K] [CharZero K]
    {A r u ζ : K} (ha : A ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hw : (r ^ 2 * u - u / r) / A ≠ 0) (n : ℕ) :
    evaluateTerms (fun (i,j) => (A ^ 2 / (r * u ^ 2)) ^ i *
      ((r ^ 2 * u - u / r) / A) ^ j) (tracePower n) =
      (∑ i, rotatedH A r u ζ i ^ n) / 3 := by
  let U := A ^ 2 / (r * u ^ 2)
  let w := (r ^ 2 * u - u / r) / A
  have hU : U ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (mul_ne_zero hr (pow_ne_zero _ hu))
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ4 : ζ ^ 4 = ζ := by rw [pow_succ ζ 3, hζ3, one_mul]
  have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ3
  have hc (i : Fin 3) : U * rotatedH A r u ζ i ^ 3 + 3 * rotatedH A r u ζ i = w := by
    let z := ζ ^ i.val
    have hz₀ : z ≠ 0 := pow_ne_zero _ hζ0
    have hz₃ : z ^ 3 = 1 := by
      unfold z
      rw [← pow_mul, Nat.mul_comm i.val 3, pow_mul, hζ3, one_pow]
    have hR : (r * z) * (u * z) ^ 2 = r * u ^ 2 := by
      linear_combination r * u ^ 2 * (hz₃)
    have hA : (r * z) ^ 2 * (u * z) = r ^ 2 * u := by
      linear_combination r ^ 2 * u * (hz₃)
    have hB : (u * z) / (r * z) = u / r := by
      field_simp
    let t := r * z
    let s := u * z
    have ht : t ≠ 0 := mul_ne_zero hr hz₀
    have hs : s ≠ 0 := mul_ne_zero hu hz₀
    change U * ((t - 1) * s / A) ^ 3 + 3 * ((t - 1) * s / A) = w
    calc
      _ = (t ^ 2 * s - s / t) / A := by
        change t * s ^ 2 = r * u ^ 2 at hR
        unfold U
        rw [← hR]
        field_simp
        ring
      _ = _ := by
        change t ^ 2 * s = r ^ 2 * u at hA
        change s / t = u / r at hB
        rw [hA, hB]
  let f := rotatedH A r u ζ
  have hf0 : f 0 = (r - 1) * u / A := by simp [f, rotatedH]
  have hf1 : f 1 = (r * ζ ^ 2 - ζ) * u / A := by
    simp [f, rotatedH]
    ring
  have hf2 : f 2 = (r * ζ - ζ ^ 2) * u / A := by
    simp [f, rotatedH]
    have hh : (r * ζ ^ 2 - 1) * (u * ζ ^ 2) = (r * ζ ^ 4 - ζ ^ 2) * u := by ring
    rw [hh, hζ4]
  have hsum : (∑ i, f i) = 0 := by
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, hf0, hf1, hf2,
      show Fin.succ (1 : Fin 2) = 2 by decide]
    simp only [Fin.sum_univ_zero, add_zero]
    field_simp
    linear_combination (r - 1) * u * hζ
  have hsq : (∑ i, f i ^ 2) = -6 / U := by
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, hf0, hf1, hf2,
      show Fin.succ (1 : Fin 2) = 2 by decide, Fin.sum_univ_zero, add_zero]
    calc
      _ = (((r ^ 2 + 1) * (1 + ζ ^ 2 + ζ ^ 4) - 2 * r * (1 + 2 * ζ ^ 3)) * u ^ 2) / A ^ 2 := by ring
      _ = _ := by
        have hh : 1 + ζ ^ 2 + ζ ^ 4 = 0 := by rw [hζ4]; linear_combination hζ
        rw [hh, hζ3]
        unfold U
        field_simp
        ring
  exact evaluate_tracePower U w f hU hw hc hsum hsq n

abbrev ProjectedExponents := ℤ × ℤ × ℤ × ℤ

def projectedTerms : List (ProjectedExponents × ℤ) :=
  collect <| determinant.terms.flatMap fun ((a, b, u, h, v), c) =>
    (tracePower h.toNat).flatMap fun ((i, k), trace) =>
      let l := -u - i
      let a' := a - 2 * l - k
      let sign : ℤ := if l % 2 = 0 then 1 else -1
      (symmetricPower (a' - b).natAbs).map fun (d, coeff) =>
        ((l, v, k, min a' b + d), c * trace * sign * coeff)

def determinantValue {K : Type} [Field K] (A B U h v : K) : K :=
  evaluateLaurent A B U h v determinant

section Evaluation

variable {K : Type} [Field K] {a b u h v : K}
variable (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hh : h ≠ 0) (hv : v ≠ 0)

local notation "ev" => evaluateLaurent a b u h v
local macro "evaluate_laurent" : tactic => `(tactic|
  simp only [evaluateLaurent_pow ha hb hu hh hv, evaluateLaurent_mul ha hb hu hh hv,
    evaluateLaurent_add, evaluateLaurent_sub, evaluateLaurent_neg,
    evaluateLaurent_monomial, zpow_zero, zpow_one, zpow_neg_one, one_mul, mul_one,
    show ev (1 : Laurent) = (1 : K) by simpa using evaluateLaurent_nat a b u h v 1,
    show ev (2 : Laurent) = (2 : K) by simpa using evaluateLaurent_nat a b u h v 2,
    show ev (3 : Laurent) = (3 : K) by simpa using evaluateLaurent_nat a b u h v 3,
    show ev (4 : Laurent) = (4 : K) by simpa using evaluateLaurent_nat a b u h v 4,
    show ev (12 : Laurent) = (12 : K) by simpa using evaluateLaurent_nat a b u h v 12])

include ha hb hu hh hv in
theorem evaluate_polyM :
    ev polyM =
      -a * (3 + u * (h ^ 2 + h + 1)) * ((12 - a * (3 * h + u * h ^ 3) - v) +
        (b - a * u - v) + 2 * b) + b / a * (h + 1) * (b - a * u - v) ^ 2 := by
  unfold polyM T J A B U H V
  evaluate_laurent
  simp only [div_eq_mul_inv]
  ring

include ha hb hu hh hv in
theorem evaluate_polyN :
    ev polyN = 4 + 4 * (b - v) ^ 2 / (a * u * v) := by
  unfold polyN B V
  evaluate_laurent
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

include ha hb hu hh hv in
theorem evaluate_polyG :
    ev polyG = a * u ^ 2 + (b + u) * v := by
  unfold polyG A B U V
  evaluate_laurent

def evaluatedColumn (a b u h v : K) (p : Laurent) : K × K × K :=
  (evaluateLaurent a b u h v (partialA p), evaluateLaurent a b u h v (partialU p),
    evaluateLaurent a b u h v (partialV p))

def scalarDet3 : (K × K × K) → (K × K × K) → (K × K × K) → K
  | (a, d, g), (b, e, h), (c, f, i) =>
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

include ha hb hu hh hv in
private theorem evaluate_det3 (p q r : Laurent × Laurent × Laurent) :
    ev (det3 p q r) = scalarDet3 (ev p.1, ev p.2.1, ev p.2.2)
      (ev q.1, ev q.2.1, ev q.2.2) (ev r.1, ev r.2.1, ev r.2.2) := by
  rcases p with ⟨p₁,p₂,p₃⟩
  rcases q with ⟨q₁,q₂,q₃⟩
  rcases r with ⟨r₁,r₂,r₃⟩
  unfold det3 scalarDet3
  evaluate_laurent

include ha hb hu hh hv in
theorem determinantValue_expanded :
    let J := b - a * u - v
    let σ := h ^ 2 + 4 / u
    let q := (-(1 + u) * σ - 2 * J * σ / (a * b), -a * σ - 2 * J / u ^ 2, -σ)
    let m := evaluatedColumn a b u h v polyM
    let n := evaluatedColumn a b u h v polyN
    let g := evaluatedColumn a b u h v polyG
    determinantValue a b u h v = -b * u * v *
      (J * σ * scalarDet3 m n g - 2 * ev polyM * scalarDet3 q n g +
        2 * ev polyN * scalarDet3 q m g) := by
  dsimp only
  unfold determinantValue determinant
  simp only [evaluateLaurent_mul ha hb hu hh hv, evaluateLaurent_sub, evaluateLaurent_add,
    evaluate_det3 ha hb hu hh hv]
  simp only [derivativeColumn, evaluatedColumn]
  unfold J sigma A B U H V
  evaluate_laurent
  simp only [div_eq_mul_inv, mul_inv_rev, zpow_neg u (2 : ℤ),
    show u ^ (2 : ℤ) = u ^ (2 : ℕ) from zpow_natCast u 2, mul_assoc, mul_left_comm, mul_comm]

end Evaluation

def projectedValue {K : Type} [Field K] (ab v s C : K) : K :=
  evaluateTerms (fun (l,j,k,p) => ab ^ l * v ^ j * s ^ k * C ^ p) projectedTerms

private theorem evaluateTerms_flatMap {α β K : Type} [CommRing K] (val : β → K)
    (f : α → List (β × ℤ)) (l : List α) :
    evaluateTerms val (l.flatMap f) = (l.map fun a => evaluateTerms val (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, evaluateTerms_append, ih, List.map_cons, List.sum_cons]

private theorem evaluateTerms_congr {α K : Type} [CommRing K]
    (f g : α → K) (l : List (α × ℤ)) (h : ∀ a ∈ l, f a.1 = g a.1) :
    evaluateTerms f l = evaluateTerms g l := by
  unfold evaluateTerms
  congr 1
  exact List.map_congr_left (fun a ha => congrArg ((a.2 : K) * ·) (h a ha))

private theorem evaluateTerms_add_div {α K : Type} [Field K]
    (f g : α → K) (t : K) (l : List (α × ℤ)) :
    evaluateTerms (fun a => (f a + g a) / t) l =
      (evaluateTerms f l + evaluateTerms g l) / t := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons a l ih =>
    change (a.2 : K) * ((f a.1 + g a.1) / t) +
        evaluateTerms (fun a => (f a + g a) / t) l =
      ((a.2 : K) * f a.1 + evaluateTerms f l + ((a.2 : K) * g a.1 + evaluateTerms g l)) / t
    rw [ih]
    ring

private theorem evaluateTerms_mean {α K : Type} [Field K] (f : Fin 3 → α → K)
    (l : List (α × ℤ)) :
    evaluateTerms (fun a => (∑ i, f i a) / 3) l =
      (∑ i, evaluateTerms (f i) l) / 3 := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons a l ih =>
    change (a.2 : K) * ((∑ i, f i a.1) / 3) +
        evaluateTerms (fun a => (∑ i, f i a) / 3) l =
      (∑ i, ((a.2 : K) * f i a.1 + evaluateTerms (f i) l)) / 3
    rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private theorem symmetrizedPower {K : Type} [Field K] [CharZero K]
    {A B : K} (ha : A ≠ 0) (hb : B ≠ 0) (hAB : A + B = 4) (a b : ℤ) :
    evaluateTerms (fun d => (A * B) ^ (min a b + d)) (symmetricPower (a - b).natAbs) =
      (A ^ a * B ^ b + B ^ a * A ^ b) / 2 := by
  let C := A * B
  have hc : C ≠ 0 := mul_ne_zero ha hb
  calc
    _ = C ^ min a b * evaluateTerms (fun d => C ^ d) (symmetricPower (a - b).natAbs) := by
      unfold evaluateTerms
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      rintro ⟨d,c⟩ _
      change (c : K) * C ^ (min a b + d) = C ^ min a b * ((c : K) * C ^ d)
      rw [zpow_add₀ hc]
      ring
    _ = _ := by
      rw [evaluate_symmetricPower hAB hc, ← zpow_natCast, ← zpow_natCast]
      by_cases hab : b ≤ a
      · rw [min_eq_right hab, Int.natAbs_of_nonneg (sub_nonneg.mpr hab)]
        unfold C
        rw [mul_zpow, zpow_sub₀ ha, zpow_sub₀ hb]
        field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hb]
      · have hab' : a ≤ b := by omega
        have hnat : (((a - b).natAbs : ℕ) : ℤ) = b - a := by
          rw [show a - b = -(b - a) by ring, Int.natAbs_neg, Int.natAbs_of_nonneg (sub_nonneg.mpr hab')]
        rw [min_eq_left hab', hnat]
        unfold C
        rw [mul_zpow, zpow_sub₀ ha, zpow_sub₀ hb]
        field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hb]
        ring

private theorem sign_zpow {K : Type} [Field K] (l : ℤ) :
    ((if l % 2 = 0 then 1 else -1 : ℤ) : K) = (-1 : K) ^ l := by
  have h : (-1 : K) ^ l = (-1 : K) ^ (l % 2) := by
    have hl : l = 2 * (l / 2) + l % 2 := by omega
    conv_lhs => rw [hl, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]
    norm_num
  by_cases hl : l % 2 = 0
  · simp [hl, h]
  · have h₁ : l % 2 = 1 := by omega
    simp [h, h₁]

private theorem substituteBase {K : Type} [Field K]
    {A B X s v : K} (ha : A ≠ 0) (hx : X ≠ 0) (hs : s ≠ 0)
    (a b u j i k : ℤ) :
    A ^ a * B ^ b * ((-A ^ 2) / X) ^ u * v ^ j * (((-A ^ 2) / X) ^ i * (s / A) ^ k) =
      ((if (-u - i) % 2 = 0 then 1 else -1 : ℤ) : K) *
        (X ^ (-u - i) * v ^ j * s ^ k) * A ^ (a - 2 * (-u - i) - k) * B ^ b := by
  have hU : ((-A ^ 2) / X) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha)) hx
  rw [sign_zpow, show (-u - i : ℤ) = -(u + i) by ring]
  rw [show A ^ a * B ^ b * ((-A ^ 2) / X) ^ u * v ^ j *
      (((-A ^ 2) / X) ^ i * (s / A) ^ k) =
      A ^ a * B ^ b * ((-A ^ 2) / X) ^ (u + i) * v ^ j * (s / A) ^ k by
        rw [zpow_add₀ hU]; ring]
  rw [div_zpow, div_zpow, show (-A ^ 2 : K) = (-1) * A ^ 2 by ring, mul_zpow,
    ← zpow_natCast A 2, ← zpow_mul A ((2 : ℕ) : ℤ) (u + i), zpow_sub₀ ha, zpow_sub₀ ha,
    show (2 * -(u + i) : ℤ) = -(2 * (u + i)) by ring,
    zpow_neg X, zpow_neg (-1 : K), zpow_neg A]
  have hsign : ((-1 : K) ^ (u + i))⁻¹ = (-1 : K) ^ (u + i) := by rw [← inv_zpow]; simp
  rw [hsign]
  field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hx]
  change B ^ b * A ^ (2 * (u + i)) * v ^ j = B ^ b * v ^ j * A ^ (2 * (u + i))
  ring

private theorem determinant_h_nonneg : ∀ t ∈ determinant.terms, 0 ≤ t.1.2.2.2.1 := by
  have h : determinant.terms.all (fun t => decide (0 ≤ t.1.2.2.2.1)) = true := by native_decide
  exact fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)

private def traceValue {K : Type} [Field K] (A B U w v : K) (a : Exponents) : K :=
  A ^ a.1 * B ^ a.2.1 * U ^ a.2.2.1 * v ^ a.2.2.2.2 *
    evaluateTerms (fun (i,k) => U ^ i * w ^ k) (tracePower a.2.2.2.1.toNat)

private theorem evaluate_rotated_determinant {K : Type} [Field K] [CharZero K]
    {A B r u v ζ : K} (ha : A ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hw : (r ^ 2 * u - u / r) / A ≠ 0) :
    evaluateTerms (traceValue A B (A ^ 2 / (r * u ^ 2)) ((r ^ 2 * u - u / r) / A) v)
      determinant.terms =
      (∑ i, determinantValue A B (A ^ 2 / (r * u ^ 2)) (rotatedH A r u ζ i) v) / 3 := by
  let U := A ^ 2 / (r * u ^ 2)
  let w := (r ^ 2 * u - u / r) / A
  let f (i : Fin 3) := monomialValue A B U (rotatedH A r u ζ i) v
  change evaluateTerms (traceValue A B U w v) determinant.terms =
    (∑ i, evaluateTerms (f i) determinant.terms) / 3
  rw [← evaluateTerms_mean]
  refine evaluateTerms_congr _ _ _ ?_
  rintro ⟨⟨a,b,j,h,k⟩, c⟩ ht
  have hh : 0 ≤ h := determinant_h_nonneg _ ht
  dsimp only [traceValue, f, monomialValue]
  rw [evaluate_tracePower_rotations ha hr hu hζ hw, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← zpow_natCast, Int.toNat_of_nonneg hh]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem projectedValue_eq {K : Type} [Field K] [CharZero K]
    {A B r u v ζ : K} (ha : A ≠ 0) (hb : B ≠ 0) (hAB : A + B = 4)
    (hr : r ≠ 0) (hu : u ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : r ^ 2 * u - u / r ≠ 0) :
    projectedValue (-(r * u ^ 2)) v (r ^ 2 * u - u / r) (A * B) =
      ((∑ i, determinantValue A B (A ^ 2 / (r * u ^ 2)) (rotatedH A r u ζ i) v) / 3 +
       (∑ i, determinantValue B A (B ^ 2 / (r * u ^ 2)) (rotatedH B r u ζ i) v) / 3) / 2 := by
  let X := -(r * u ^ 2)
  let s := r ^ 2 * u - u / r
  let C := A * B
  let U (t : K) := t ^ 2 / (r * u ^ 2)
  let w (t : K) := s / t
  let V (t : ProjectedExponents) := X ^ t.1 * v ^ t.2.1 * s ^ t.2.2.1 * C ^ t.2.2.2
  have hx : X ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hr (pow_ne_zero _ hu))
  have hU (t : K) : U t = (-t ^ 2) / X := by simp [U, X]
  rw [← evaluate_rotated_determinant ha hr hu hζ (div_ne_zero hs ha),
    ← evaluate_rotated_determinant hb hr hu hζ (div_ne_zero hs hb), ← evaluateTerms_add_div]
  unfold projectedValue projectedTerms
  change evaluateTerms V (collect _) = _
  rw [evaluateTerms_collect, evaluateTerms_flatMap]
  generalize determinant.terms = terms
  unfold evaluateTerms at *
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨⟨a,b,j,h,k⟩,c⟩ _
  change evaluateTerms V (_ : List (ProjectedExponents × ℤ)) =
    (c : K) * ((traceValue A B (U A) (w A) v (a,b,j,h,k) +
      traceValue B A (U B) (w B) v (a,b,j,h,k)) / 2)
  rw [evaluateTerms_flatMap]
  have hterm (t : (ℤ × ℤ) × ℤ) :
      evaluateTerms V ((symmetricPower (a - 2 * (-j - t.1.1) - t.1.2 - b).natAbs).map
        (fun (d,d') => ((-j-t.1.1,k,t.1.2,min (a-2*(-j-t.1.1)-t.1.2) b+d),
          c*t.2*(if (-j-t.1.1)%2 = 0 then 1 else -1)*d'))) =
      (c : K) * (t.2 : K) *
        ((A ^ a * B ^ b * (U A) ^ j * v ^ k * ((U A) ^ t.1.1 * (w A) ^ t.1.2) +
          B ^ a * A ^ b * (U B) ^ j * v ^ k * ((U B) ^ t.1.1 * (w B) ^ t.1.2)) / 2) := by
    rcases t with ⟨⟨i,m⟩,tr⟩
    let l := -j - i
    let e := a - 2 * l - m
    let sign : ℤ := if l % 2 = 0 then 1 else -1
    have h := evaluateTerms_map_factor (fun d => C ^ (min e b + d)) V
      (fun d => (l,k,m,min e b+d)) (c * tr * sign) (X ^ l * v ^ k * s ^ m)
        (fun _ => rfl) (symmetricPower (e - b).natAbs)
    change _ = (c : K) * (tr : K) *
        ((A ^ a * B ^ b * (U A) ^ j * v ^ k * ((U A) ^ i * (w A) ^ m) +
          B ^ a * A ^ b * (U B) ^ j * v ^ k * ((U B) ^ i * (w B) ^ m)) / 2)
    rw [h, symmetrizedPower ha hb hAB e b, hU A, hU B]
    unfold w
    rw [substituteBase ha hx hs a b j k i m, substituteBase hb hx hs a b j k i m]
    push_cast
    simp only [sign, Int.cast_ite, Int.cast_neg, Int.cast_one]
    dsimp only [e, l, s]
    ring
  simp_rw [hterm]
  dsimp only [traceValue]
  generalize tracePower h.toNat = ts
  induction ts with
  | nil => simp [evaluateTerms]
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rcases t with ⟨⟨i,m⟩,tr⟩
    simp only [evaluateTerms, List.map_cons, List.sum_cons]
    ring

def validExponents (indices : ProjectedExponents) : Prop :=
  let (l, j, k, p) := indices
  (-3) ≤ l ∧ l ≤ 1 ∧ -1 ≤ j ∧ j ≤ 5 ∧ 0 ≤ k ∧ k ≤ 3 ∧ -4 ≤ p ∧ p ≤ 5 ∧
    -1 ≤ 4 - 2 * l - j - k - 5 * (p / 2)

instance (indices : ProjectedExponents) : Decidable (validExponents indices) := by
  rcases indices with ⟨l, j, k, p⟩
  unfold validExponents
  infer_instance

def inner (l j k n : ℤ) : ℚ :=
  if n < 0 ∨ n - l < 0 ∨ n - j < 0 ∨ 2 * n - 2 * l < k then 0
  else
    let d := 4 - 2 * l - j - k
    let num := (5 * n + d).toNat.factorial * (2 * n - 2 * l).toNat.descFactorial k.toNat
    let den := n.toNat.factorial * (n + 2).toNat.factorial *
      (n - j).toNat.factorial * (n - l).toNat.factorial ^ 2
    (num : ℚ) / (den : ℚ) * (12 : ℚ) ^ (-d - 2 : ℤ)

def leftContribution (e : ℤ) : ProjectedExponents × ℤ → ℚ
  | ((l, j, k, p), c) =>
    if (e - p) % 2 = 0 then
      let n := (e - p) / 2
      (c : ℚ) * inner l j k n * (12 : ℚ) ^ (-5 * n : ℤ)
    else 0

def leftCoeff (e : ℤ) : ℚ := (projectedTerms.map (leftContribution e)).sum

structure Cubic where
  factor : ℚ
  constant : ℤ
  linear : ℤ
  quadratic : ℤ
  cubic : ℤ

def Cubic.eval (h : Cubic) (x : ℚ) : ℚ :=
  h.factor * (((h.cubic : ℚ) * x + h.quadratic) * x ^ 2 + h.linear * x + h.constant)

def mainWeight : Cubic := ⟨1, 30, 445, 2247, 2924⟩

def correctors : List (ℤ × Cubic) :=
  [(-6, ⟨301989888 / 175, 0, 0, 0, 1⟩),
   (-5, ⟨-155713536 / 175, 0, 0, 0, 1⟩),
   (-4, ⟨32768 / 4725, -120, -1130, -3665, 2923⟩),
   (-3, ⟨512 / 1575, 1320, 12430, 34015, 61573⟩),
   (-2, ⟨128 / 8505, -1284, -5212, 39, 89578⟩),
   (-1, ⟨-1 / 8505, 28464, 315490, 931875, 944375⟩),
   (0, ⟨-1 / 102060, 129930, 1200745, 3295068, 2403125⟩)]

def diagonalCoeff (h : Cubic) (e : ℤ) : ℚ :=
  if e < 0 ∨ e % 2 ≠ 0 then 0
  else
    let n := (e / 2).toNat
    (fiveCoefficient n : ℚ) / 12 ^ (5 * n) * h.eval n

def correction (e : ℤ) (row : ℤ × Cubic) : ℚ :=
  (4 * (e : ℚ) + 2) * diagonalCoeff row.2 (e - row.1) -
    (e : ℚ) * diagonalCoeff row.2 (e - 1 - row.1)

def rightCoeff (e : ℤ) : ℚ :=
  (4 * diagonalCoeff mainWeight e - diagonalCoeff mainWeight (e - 1)) / 540 +
    (correctors.map (correction e)).sum

theorem mainWeight_eval (x : ℚ) : mainWeight.eval x = weight x := by
  unfold mainWeight Cubic.eval weight
  push_cast
  ring

set_option maxRecDepth 4096 in
theorem projected_support :
    projectedTerms.length = 179 ∧
      ∀ t ∈ projectedTerms, validExponents t.1 := by
  native_decide

set_option maxRecDepth 4096 in
theorem finite_coefficients (i : Fin 88) :
    leftCoeff ((i.val : ℤ) - 6) = rightCoeff ((i.val : ℤ) - 6) := by
  have h : ∀ j : Fin 88, leftCoeff ((j.val : ℤ) - 6) = rightCoeff ((j.val : ℤ) - 6) := by
    native_decide
  exact h i

end Lean360.Certificate
