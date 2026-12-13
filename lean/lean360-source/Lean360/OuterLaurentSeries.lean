import Lean360.InnerFactorials
import Lean360.LaurentIdentity
import Lean360.OuterCircleMoments

open MeasureTheory Set

namespace Lean360

private def outerInterval : Set ℝ := Ioc 0 (2 * Real.pi)
noncomputable def outerC (x : ℝ) : ℂ := circleC (circleMap 0 outerRadius x)

private theorem outerC_nonzero (x : ℝ) : outerC x ≠ 0 := circleC_ne_zero one_lt_outerRadius x

private theorem continuous_outerC : Continuous outerC := by
  let Q := circleMap 0 outerRadius
  have hq : Continuous Q := by
    rw [show Q = fun x : ℝ => (outerRadius : ℂ) * Complex.exp ((x : ℂ) * Complex.I) from
      funext (circleMap_zero _)]
    exact continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have hQ₀ (x : ℝ) : Q x ≠ 0 := by
    have h := norm_circleMap_zero outerRadius x
    change ‖Q x‖ = |outerRadius| at h
    exact norm_pos_iff.mp (by rw [h]; norm_num [outerRadius])
  have hi := hq.inv₀ hQ₀
  exact ((continuous_const.add hq).add hi).mul ((continuous_const.sub hq).sub hi)

private theorem outerC_bound (x : ℝ) : ‖outerC x‖ ≤ 41 / 10 := by
  apply (norm_circleC_lt ?_).le
  rw [norm_circleMap_zero, abs_of_pos (zero_lt_one.trans one_lt_outerRadius)]

private noncomputable def diagonalMode (n : ℕ) (x : ℝ) : ℂ :=
  fiveCoefficient n * (outerC x ^ 2 / 12 ^ (5 : ℕ)) ^ n

private theorem diagonalMode_bound (n : ℕ) (x : ℝ) :
    ‖diagonalMode n x‖ ≤ (1 / 4 : ℝ) ^ n := by
  have h₀ : ‖(fiveCoefficient n : ℂ)‖ = (fiveCoefficient n : ℝ) := by
    unfold fiveCoefficient
    simp [norm_pow]
  simp only [diagonalMode, norm_mul, h₀, norm_pow, norm_div]
  rw [show ‖(12 : ℂ)‖ = 12 by norm_num]
  calc
    _ ≤ (5 : ℝ) ^ (5 * n) * (((41 / 10 : ℝ) ^ 2) / (12 : ℝ) ^ 5) ^ n := by
      gcongr
      · exact fiveCoefficient_le n
      · exact outerC_bound x
    _ ≤ _ := by
      rw [pow_mul (5 : ℝ), ← mul_pow]
      gcongr
      norm_num

private theorem continuous_diagonalMode (n : ℕ) : Continuous (diagonalMode n) :=
  continuous_const.mul (((continuous_outerC.pow 2).div_const _).pow n)

private theorem hasSum_outer_integral {f : ℕ → ℝ → ℂ} {bound : ℕ → ℝ}
    (hb : Summable bound) (hc : ∀ n, Continuous (f n))
    (hbound : ∀ n x, x ∈ outerInterval → ‖f n x‖ ≤ bound n) :
    HasSum (fun n => ∫ x in outerInterval, f n x) (∫ x in outerInterval, ∑' n, f n x) := by
  have hfin : volume outerInterval < ⊤ := measure_Ioc_lt_top
  have hi (n : ℕ) : IntegrableOn (f n) outerInterval :=
    ((hc n).intervalIntegrable 0 (2 * Real.pi)).1
  apply hasSum_integral_of_summable_integral_norm hi
  refine (hb.mul_right (volume.real outerInterval)).of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro n
  have h := norm_setIntegral_le_of_norm_le_const hfin
    (fun x hx => by simpa using hbound n x hx) (f := fun x => ‖f n x‖)
  have h₀ : 0 ≤ ∫ x in outerInterval, ‖f n x‖ := integral_nonneg (fun _ => norm_nonneg _)
  rwa [Real.norm_of_nonneg h₀] at h

noncomputable def mainOuterMode (n : ℕ) (x : ℝ) : ℂ :=
  (4 - outerC x) / 540 * weight (n : ℂ) * diagonalMode n x

private theorem continuous_mainOuterMode (n : ℕ) : Continuous (mainOuterMode n) :=
  (((continuous_const.sub continuous_outerC).div_const _).mul continuous_const).mul
    (continuous_diagonalMode n)

private theorem norm_mainOuterMode_le (n : ℕ) (x : ℝ) :
    ‖mainOuterMode n x‖ ≤ 5646 * ((n : ℝ) + 1) ^ 3 * (1 / 4 : ℝ) ^ n := by
  have hC : ‖(4 - outerC x) / 540‖ ≤ 1 := by
    rw [norm_div]
    norm_num
    have h := norm_sub_le (4 : ℂ) (outerC x)
    norm_num at h
    linarith [outerC_bound x]
  have hw : ‖weight (n : ℂ)‖ ≤ 5646 * ((n : ℝ) + 1) ^ 3 := by
    have h : weight (n : ℂ) = ((weight (n : ℝ) : ℝ) : ℂ) := by unfold weight; push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (Nat.cast_nonneg n))]
    exact weight_le (Nat.cast_nonneg n)
  simp only [mainOuterMode, norm_mul]
  calc
    _ ≤ (1 * (5646 * ((n : ℝ) + 1) ^ 3)) * (1 / 4 : ℝ) ^ n := by gcongr; exact diagonalMode_bound n x
    _ = _ := by ring

theorem integral_mainOuterMode :
    (∫ x in outerInterval, ∑' n, mainOuterMode n x) =
      (2 * Real.pi : ℂ) * (outerAverage : ℂ) / 270 := by
  have hb := summable_cubic_mul_geometric (r := 1 / 4) (by norm_num) (by norm_num) 5646
  have hs := hasSum_outer_integral hb continuous_mainOuterMode (fun n x _ => norm_mainOuterMode_le n x)
  have he (n : ℕ) : (∫ x in outerInterval, mainOuterMode n x) =
      (2 * Real.pi : ℂ) * (term n : ℂ) / 270 := by
    have h₀ (x : ℝ) : mainOuterMode n x = (4 - outerC x) / 540 *
        (weight (n : ℂ) * fiveCoefficient n) * (outerC x ^ 2 / 12 ^ (5 : ℕ)) ^ n := by
      unfold mainOuterMode diagonalMode
      ring
    simp_rw [h₀]
    exact integral_circleC_series_term (zero_lt_one.trans one_lt_outerRadius) n
  have ht := ((Complex.ofRealCLM.hasSum summable_term.hasSum).mul_left (2 * Real.pi : ℂ)).div_const 270
  rw [← outerAverage_eq_tsum] at ht
  exact hs.unique (ht.congr_fun (fun n => he n))

private noncomputable def cubicOnNat (H : Certificate.Cubic) (n : ℕ) : ℂ :=
  (H.factor : ℂ) * ((H.cubic : ℂ) * (n : ℂ) ^ 3 +
    (H.quadratic : ℂ) * (n : ℂ) ^ 2 + (H.linear : ℂ) * (n : ℂ) + (H.constant : ℂ))

private theorem cubicOnNat_eq (H : Certificate.Cubic) (n : ℕ) :
    cubicOnNat H n = (H.eval (n : ℚ) : ℂ) := by
  unfold cubicOnNat Certificate.Cubic.eval
  push_cast
  ring

private noncomputable def cubicBound (H : Certificate.Cubic) : ℝ :=
  ‖(H.factor : ℂ)‖ * (‖(H.cubic : ℂ)‖ + ‖(H.quadratic : ℂ)‖ +
    ‖(H.linear : ℂ)‖ + ‖(H.constant : ℂ)‖)

private theorem norm_cubicOnNat_le (H : Certificate.Cubic) (n : ℕ) :
    ‖cubicOnNat H n‖ ≤ cubicBound H * ((n : ℝ) + 1) ^ 3 := by
  let t := (n : ℝ) + 1
  let a := (H.cubic : ℂ) * (n : ℂ) ^ 3
  let b := (H.quadratic : ℂ) * (n : ℂ) ^ 2
  let c := (H.linear : ℂ) * (n : ℂ)
  let d := (H.constant : ℂ)
  have ht : 1 ≤ t := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht' (k : ℕ) (hk : k ≤ 3) : (n : ℝ) ^ k ≤ t ^ 3 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by unfold t; linarith) _).trans (pow_le_pow_right₀ ht hk)
  have hsum : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hA : ‖a‖ ≤ ‖(H.cubic : ℂ)‖ * t ^ 3 := by
    change ‖(H.cubic : ℂ) * (n : ℂ) ^ 3‖ ≤ _
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (ht' 3 le_rfl) (norm_nonneg _)
  have hB : ‖b‖ ≤ ‖(H.quadratic : ℂ)‖ * t ^ 3 := by
    change ‖(H.quadratic : ℂ) * (n : ℂ) ^ 2‖ ≤ _
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (ht' 2 (by decide)) (norm_nonneg _)
  have hC : ‖c‖ ≤ ‖(H.linear : ℂ)‖ * t ^ 3 := by
    change ‖(H.linear : ℂ) * (n : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using ht' 1 (by decide)) (norm_nonneg _)
  have hD : ‖d‖ ≤ ‖d‖ * t ^ 3 :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht)
  calc
    _ = ‖(H.factor : ℂ)‖ * ‖a + b + c + d‖ := norm_mul _ _
    _ ≤ ‖(H.factor : ℂ)‖ * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ ‖(H.factor : ℂ)‖ * (‖(H.cubic : ℂ)‖ * t ^ 3 +
        ‖(H.quadratic : ℂ)‖ * t ^ 3 + ‖(H.linear : ℂ)‖ * t ^ 3 + ‖d‖ * t ^ 3) := by gcongr
    _ = _ := by unfold cubicBound t d; ring

private noncomputable def correctionFactor (e : ℤ) (x : ℝ) : ℂ :=
  (4 * (e : ℂ) + 2) - ((e : ℂ) + 1) * outerC x

noncomputable def correctorOuterMode (m : ℤ) (H : Certificate.Cubic) (n : ℕ) (x : ℝ) : ℂ :=
  outerC x ^ m * cubicOnNat H n * diagonalMode n x * correctionFactor (m + 2 * (n : ℤ)) x

private theorem correctionFactor_bound (m : ℤ) (n : ℕ) (x : ℝ) :
    ‖correctionFactor (m + 2 * (n : ℤ)) x‖ ≤
      (9 * (‖(m : ℂ)‖ + 2) + 7) * ((n : ℝ) + 1) := by
  let e : ℤ := m + 2 * (n : ℤ)
  have hC : ‖outerC x‖ ≤ 5 := (outerC_bound x).trans (by norm_num)
  have he0 : ‖(e : ℂ)‖ ≤ ‖(m : ℂ)‖ + 2 * (n : ℝ) := by
    have h := norm_add_le (m : ℂ) (2 * (n : ℂ))
    simpa [e, norm_mul, Complex.norm_natCast] using h
  have he : ‖(e : ℂ)‖ ≤ (‖(m : ℂ)‖ + 2) * ((n : ℝ) + 1) := by
    nlinarith [mul_nonneg (norm_nonneg (m : ℂ)) (Nat.cast_nonneg (α := ℝ) n)]
  have h₁ : ‖4 * (e : ℂ) + 2‖ ≤ 4 * ‖(e : ℂ)‖ + 2 := by
    simpa [norm_mul] using norm_add_le (4 * (e : ℂ)) (2 : ℂ)
  have h₂ : ‖(e : ℂ) + 1‖ ≤ ‖(e : ℂ)‖ + 1 := by simpa using norm_add_le (e : ℂ) (1 : ℂ)
  have h₃ : ‖((e : ℂ) + 1) * outerC x‖ ≤ (‖(e : ℂ)‖ + 1) * 5 := by
    rw [norm_mul]
    gcongr
  have h := (norm_sub_le (4 * (e : ℂ) + 2) (((e : ℂ) + 1) * outerC x)).trans
    (add_le_add h₁ h₃)
  change ‖(4 * (e : ℂ) + 2) - ((e : ℂ) + 1) * outerC x‖ ≤ _
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem summable_quartic_geom (B : ℝ) :
    Summable (fun n : ℕ => B * ((n : ℝ) + 1) ^ 4 * (1 / 4 : ℝ) ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 4
    (r := (1 / 4 : ℝ)) (by norm_num)
  have hs := ((summable_nat_add_iff 1).2 h).mul_left (B / (1 / 4 : ℝ))
  apply hs.congr
  intro n
  push_cast
  rw [pow_succ (1 / 4 : ℝ) n]
  ring

private theorem summable_norm_correctorOuterMode (m : ℤ) (H : Certificate.Cubic) :
    ∃ bound : ℕ → ℝ, Summable bound ∧ ∀ n x, x ∈ outerInterval → ‖correctorOuterMode m H n x‖ ≤ bound n := by
  have hcm := continuous_outerC.zpow₀ m (fun x => Or.inl (outerC_nonzero x))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcm.continuousOn
  let K := 9 * (‖(m : ℂ)‖ + 2) + 7
  refine ⟨fun n => (B * cubicBound H * K) * ((n : ℝ) + 1) ^ 4 * (1 / 4 : ℝ) ^ n,
    summable_quartic_geom _, ?_⟩
  intro n x hx
  have hBx := hB x (Ioc_subset_Icc_self hx)
  have hB₀ := (norm_nonneg _).trans hBx
  have hc := norm_cubicOnNat_le H n
  have hc₀ : 0 ≤ cubicBound H := by unfold cubicBound; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hbound := correctionFactor_bound m n x
  simp only [correctorOuterMode, norm_mul]
  calc
    _ ≤ (B * (cubicBound H * ((n : ℝ) + 1) ^ 3) * (1 / 4 : ℝ) ^ n) *
        (K * ((n : ℝ) + 1)) := by gcongr; exact diagonalMode_bound n x
    _ = _ := by ring

private theorem continuous_correctorOuterMode (m : ℤ) (H : Certificate.Cubic) (n : ℕ) :
    Continuous (correctorOuterMode m H n) := by
  have h₁ := continuous_outerC.zpow₀ m (fun x => Or.inl (outerC_nonzero x))
  have h₂ : Continuous (correctionFactor (m + 2 * (n : ℤ))) :=
    continuous_const.sub (continuous_const.mul continuous_outerC)
  exact ((h₁.mul continuous_const).mul (continuous_diagonalMode n)).mul h₂

theorem integral_correctorOuterMode (m : ℤ) (H : Certificate.Cubic) :
    (∫ x in outerInterval, ∑' n, correctorOuterMode m H n x) = 0 := by
  obtain ⟨bound, hb, hb'⟩ := summable_norm_correctorOuterMode m H
  have hs := hasSum_outer_integral hb (continuous_correctorOuterMode m H) hb'
  have he (n : ℕ) : (∫ x in outerInterval, correctorOuterMode m H n x) = 0 := by
    let e := m + 2 * (n : ℤ)
    let c : ℂ := cubicOnNat H n * fiveCoefficient n / 12 ^ (5 * n)
    let g (x : ℝ) :=
      (4 * (e : ℂ) + 2) * outerC x ^ e - ((e : ℂ) + 1) * outerC x ^ (e + 1)
    have h (x : ℝ) : correctorOuterMode m H n x = c * g x := by
      unfold correctorOuterMode diagonalMode correctionFactor g
      rw [div_pow, ← pow_mul, ← pow_mul,
        show (outerC x) ^ (2 * n : ℕ) = (outerC x) ^ ((2 * n : ℕ) : ℤ) from (zpow_natCast _ _).symm,
        zpow_add₀ (outerC_nonzero x) e 1, zpow_one,
        zpow_add₀ (outerC_nonzero x) m (2 * (n : ℤ))]
      unfold c e
      push_cast
      ring
    simp_rw [h]
    exact (integral_const_mul c g (μ := volume.restrict outerInterval)).trans
      ((congrArg (c * ·) (integral_circleC_correction one_lt_outerRadius e)).trans (mul_zero _))
  simp only [he] at hs
  exact hs.unique (hasSum_zero (α := ℂ) (β := ℕ))

private noncomputable def shiftedMode (H : Certificate.Cubic) (m : ℤ) (a b : ℂ)
    (n : ℕ) (x : ℝ) : ℂ :=
  outerC x ^ m * cubicOnNat H n * diagonalMode n x * (a * ((m + 2 * (n : ℤ) : ℤ) : ℂ) + b)

private theorem summable_shiftedMode (H : Certificate.Cubic) (m : ℤ) (a b : ℂ) (x : ℝ) :
    Summable (fun n => shiftedMode H m a b n x) := by
  let L := ‖a‖ * (‖(m : ℂ)‖ + 2) + ‖b‖
  have hL₀ : 0 ≤ L := by unfold L; positivity
  have hC₀ : 0 ≤ cubicBound H := by unfold cubicBound; positivity
  apply (summable_quartic_geom (‖outerC x ^ m‖ * cubicBound H * L)).of_norm_bounded
  intro n
  have he₀ : ‖((m + 2 * (n : ℤ) : ℤ) : ℂ)‖ ≤ ‖(m : ℂ)‖ + 2 * (n : ℝ) := by
    simpa [norm_mul] using norm_add_le (m : ℂ) (2 * (n : ℂ))
  have hL : ‖a * ((m + 2 * (n : ℤ) : ℤ) : ℂ) + b‖ ≤ L * ((n : ℝ) + 1) := by
    have h := norm_add_le (a * ((m + 2 * (n : ℤ) : ℤ) : ℂ)) b
    rw [norm_mul] at h
    have h' := mul_le_mul_of_nonneg_left he₀ (norm_nonneg a)
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hMul := mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg (m : ℂ))) hn
    have hbMul := mul_nonneg (norm_nonneg b) hn
    unfold L
    nlinarith only [h, h', hMul, hbMul, norm_nonneg a]
  simp only [shiftedMode, norm_mul]
  calc
    _ ≤ (‖outerC x ^ m‖ * (cubicBound H * ((n : ℝ) + 1) ^ 3) * (1 / 4 : ℝ) ^ n) *
        (L * ((n : ℝ) + 1)) := by
      have h₁ := norm_cubicOnNat_le H n
      have h₂ := diagonalMode_bound n x
      gcongr
    _ = _ := by ring

private noncomputable def shiftedLaurentTerm
    (H : Certificate.Cubic) (m : ℤ) (a b : ℂ) (x : ℝ) (e : ℤ) : ℂ :=
  (a * (e : ℂ) + b) * (Certificate.diagonalCoeff H (e - m) : ℂ) * outerC x ^ e

private theorem shiftedLaurentTerm_on_mode
    (H : Certificate.Cubic) (m : ℤ) (a b : ℂ) (x : ℝ) (n : ℕ) :
    shiftedLaurentTerm H m a b x (m + 2 * (n : ℤ)) = shiftedMode H m a b n x := by
  have h₀ : (m + 2 * (n : ℤ)) - m = 2 * (n : ℤ) := by ring
  have hn : (2 * (n : ℤ) / 2).toNat = n := by omega
  unfold shiftedLaurentTerm shiftedMode Certificate.diagonalCoeff
  rw [h₀, if_neg (by omega)]
  simp only [hn]
  rw [cubicOnNat_eq, diagonalMode, zpow_add₀ (outerC_nonzero x) m,
    show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    div_pow, ← pow_mul, ← pow_mul]
  unfold fiveCoefficient
  push_cast
  ring

private theorem hasSum_shiftedLaurent
    (H : Certificate.Cubic) (m : ℤ) (a b : ℂ) (x : ℝ) :
    HasSum (shiftedLaurentTerm H m a b x) (∑' n, shiftedMode H m a b n x) := by
  have hInj : Function.Injective (fun n : ℕ => m + 2 * (n : ℤ)) := by
    intro i j h
    change m + 2 * (i : ℤ) = m + 2 * (j : ℤ) at h
    omega
  have hElse (e : ℤ) (he : e ∉ Set.range (fun n : ℕ => m + 2 * (n : ℤ))) :
      shiftedLaurentTerm H m a b x e = 0 := by
    have he' : e - m < 0 ∨ (e - m) % 2 ≠ 0 := by
      by_contra! hn
      refine he ⟨((e - m) / 2).toNat, ?_⟩
      change m + 2 * (((e - m) / 2).toNat : ℤ) = e
      omega
    rw [shiftedLaurentTerm, Certificate.diagonalCoeff, if_pos he']
    simp
  apply (hInj.hasSum_iff hElse).mp
  exact (summable_shiftedMode H m a b x).hasSum.congr_fun fun n =>
    shiftedLaurentTerm_on_mode H m a b x n

private theorem hasSum_mainLaurent (x : ℝ) :
    HasSum (fun e : ℤ =>
      (((4 * Certificate.diagonalCoeff Certificate.mainWeight e -
        Certificate.diagonalCoeff Certificate.mainWeight (e - 1)) / 540 : ℚ) : ℂ) *
        outerC x ^ e) (∑' n, mainOuterMode n x) := by
  let H := Certificate.mainWeight
  have h₁ := hasSum_shiftedLaurent H 0 0 (4 / 540) x
  have h₂ := hasSum_shiftedLaurent H 1 0 (1 / 540) x
  have hn (n : ℕ) : shiftedMode H 0 0 (4 / 540) n x - shiftedMode H 1 0 (1 / 540) n x =
      mainOuterMode n x := by
    have hw : cubicOnNat H n = weight (n : ℂ) := by
      rw [cubicOnNat_eq, Certificate.mainWeight_eval]
      unfold weight
      push_cast
      ring
    simp only [mainOuterMode, shiftedMode, hw, zpow_zero, zpow_one, zero_mul, zero_add, one_mul]
    ring
  have hs := (h₁.sub h₂)
  rw [← (summable_shiftedMode H 0 0 (4 / 540) x).tsum_sub
    (summable_shiftedMode H 1 0 (1 / 540) x), tsum_congr hn] at hs
  refine hs.congr_fun fun e => ?_
  simp only [shiftedLaurentTerm, zero_mul, zero_add, sub_zero]
  push_cast
  ring

private theorem hasSum_correctorLaurent (x : ℝ) (row : ℤ × Certificate.Cubic) :
    HasSum (fun e : ℤ => (Certificate.correction e row : ℂ) * outerC x ^ e)
      (∑' n, correctorOuterMode row.1 row.2 n x) := by
  rcases row with ⟨m, H⟩
  have hn (n : ℕ) : shiftedMode H m 4 2 n x - shiftedMode H (m + 1) 1 0 n x =
      correctorOuterMode m H n x := by
    simp only [shiftedMode, correctorOuterMode, correctionFactor, one_mul, add_zero,
      zpow_add₀ (outerC_nonzero x) m 1, zpow_one]
    push_cast
    ring
  have hs := (hasSum_shiftedLaurent H m 4 2 x).sub (hasSum_shiftedLaurent H (m + 1) 1 0 x)
  rw [← (summable_shiftedMode H m 4 2 x).tsum_sub
    (summable_shiftedMode H (m + 1) 1 0 x), tsum_congr hn] at hs
  refine hs.congr_fun fun e => ?_
  simp only [shiftedLaurentTerm, Certificate.correction, one_mul, add_zero]
  rw [show e - (m + 1) = e - 1 - m by omega]
  push_cast
  ring

private theorem hasSum_correctors_list (x : ℝ) (rows : List (ℤ × Certificate.Cubic)) :
    HasSum (fun e : ℤ => ((rows.map (Certificate.correction e)).sum : ℂ) * outerC x ^ e)
      (rows.map fun row => ∑' n, correctorOuterMode row.1 row.2 n x).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ((hasSum_correctorLaurent x row).add ih).congr_fun fun e => ?_
    simp only [Rat.cast_add, add_mul]

theorem hasSum_certificate_outer (x : ℝ) :
    HasSum (fun e : ℤ => (Certificate.leftCoeff e : ℂ) * outerC x ^ e)
      ((∑' n, mainOuterMode n x) +
        (Certificate.correctors.map fun row => ∑' n, correctorOuterMode row.1 row.2 n x).sum) := by
  refine ((hasSum_mainLaurent x).add (hasSum_correctors_list x Certificate.correctors)).congr_fun fun e => ?_
  rw [Certificate.coefficients_eq]
  simp only [Certificate.rightCoeff, Rat.cast_add, add_mul]

private theorem integrable_outer_tsum {f : ℕ → ℝ → ℂ} {bound : ℕ → ℝ}
    (hb : Summable bound) (hc : ∀ n, Continuous (f n))
    (ht : ∀ n x, x ∈ outerInterval → ‖f n x‖ ≤ bound n) :
    IntegrableOn (fun x => ∑' n, f n x) outerInterval := by
  have hcont := continuousOn_tsum (fun n => (hc n).continuousOn) hb ht
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioc) (∑' n, bound n)
  filter_upwards [ae_restrict_mem (μ := volume) (s := outerInterval) measurableSet_Ioc] with x hx
  have hnorm := hb.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ht n x hx)
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n => ht n x hx) hb)

private theorem integrable_mainSeries :
    IntegrableOn (fun x => ∑' n, mainOuterMode n x) outerInterval :=
  integrable_outer_tsum (summable_cubic_mul_geometric (r := 1 / 4) (by norm_num) (by norm_num) 5646)
    continuous_mainOuterMode (fun n x _ => norm_mainOuterMode_le n x)

private theorem integrable_correctorSeries (m : ℤ) (H : Certificate.Cubic) :
    IntegrableOn (fun x => ∑' n, correctorOuterMode m H n x) outerInterval := by
  obtain ⟨bound, hb, hb'⟩ := summable_norm_correctorOuterMode m H
  exact integrable_outer_tsum hb (continuous_correctorOuterMode m H) hb'

private theorem correctorSeries_list (rows : List (ℤ × Certificate.Cubic)) :
    IntegrableOn (fun x => (rows.map fun row => ∑' n, correctorOuterMode row.1 row.2 n x).sum)
      outerInterval ∧
    (∫ x in outerInterval, (rows.map fun row => ∑' n, correctorOuterMode row.1 row.2 n x).sum) = 0 := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(integrable_correctorSeries row.1 row.2).add ih.1, ?_⟩
    rw [integral_add (integrable_correctorSeries row.1 row.2) ih.1,
      integral_correctorOuterMode, ih.2, add_zero]

theorem integral_certificate_outer :
    (∫ x in outerInterval, ∑' e : ℤ, (Certificate.leftCoeff e : ℂ) * outerC x ^ e) =
      (2 * Real.pi : ℂ) * (outerAverage : ℂ) / 270 := by
  have he (x : ℝ) := (hasSum_certificate_outer x).tsum_eq
  simp_rw [he]
  have h := correctorSeries_list Certificate.correctors
  rw [integral_add integrable_mainSeries h.1, h.2, add_zero, integral_mainOuterMode]

end Lean360
