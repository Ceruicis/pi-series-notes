import Lean360.OuterLaurentSeries

open MeasureTheory Set

namespace Lean360

abbrev ProjectedTerm := Certificate.ProjectedExponents × ℤ

noncomputable def projectedMonomialIntegrand (β : ℝ) (a : ProjectedTerm)
    (x : InnerAngles) : ℂ :=
  (a.2 : ℂ) * outerC β ^ a.1.2.2.2 *
    (innerAmplitude a.1.1 a.1.2.1 a.1.2.2.1.toNat x /
      (angleFunctions outerRadius).Y (Fin.cons β x) ^ 5)

noncomputable def projectedAngularAverage : ℂ :=
  (∫ β in Ioc (0 : ℝ) (2 * Real.pi),
    (∫ x in innerBox, (Certificate.projectedTerms.map (fun a =>
      projectedMonomialIntegrand β a x)).sum) / (2 * Real.pi : ℂ) ^ 3) / (2 * Real.pi : ℂ)

private theorem integrable_projectedMonomial (β : ℝ) (a : ProjectedTerm) :
    IntegrableOn (projectedMonomialIntegrand β a) innerBox := by
  have hcons : Continuous (fun x : InnerAngles => (@Fin.cons 3 (fun _ => ℝ) β x)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · simp only [Fin.cons_succ]
      exact continuous_apply j
  have hY := continuous_pairingY.comp hcons
  have hI : Continuous (innerAmplitude a.1.1 a.1.2.1 a.1.2.2.1.toNat) :=
    continuous_innerAmplitude _ _ _
  exact integrableOn_innerBox (continuous_const.mul
    (hI.div (hY.pow 5) (fun x => pow_ne_zero _ (angle_Y_ne_zero (Fin.cons β x)))))

private theorem hasSum_projectedMonomial (β : ℝ) (t : ProjectedTerm) (ht : 0 ≤ t.1.2.2.1) :
    HasSum (fun e : ℤ => (Certificate.leftContribution e t : ℂ) * outerC β ^ e)
      ((∫ x in innerBox, projectedMonomialIntegrand β t x) / (2 * Real.pi : ℂ) ^ 3) := by
  rcases t with ⟨⟨l,j,k,p⟩, c⟩
  change 0 ≤ k at ht
  let C := outerC β
  let Y (x : InnerAngles) := (angleFunctions outerRadius).Y (Fin.cons β x)
  let mult := (c : ℂ) * C ^ p
  have hs := (hasSum_pairing_inner_moment β l j k.toNat).mul_left mult
  have hInj : Function.Injective (fun n : ℕ => p + 2 * (n : ℤ)) := by
    intro m n h
    change p + 2 * (m : ℤ) = p + 2 * (n : ℤ) at h
    omega
  have hSupport (e : ℤ) (he : e ∉ Set.range (fun n : ℕ => p + 2 * (n : ℤ))) :
      (Certificate.leftContribution e ((l,j,k,p),c) : ℂ) * C ^ e = 0 := by
    simp only [Certificate.leftContribution]
    by_cases hp : (e - p) % 2 = 0
    · rw [if_pos hp]
      have hn : (e - p) / 2 < 0 := by
        by_contra! hh
        refine he ⟨((e - p) / 2).toNat, ?_⟩
        change p + 2 * (((e - p) / 2).toNat : ℤ) = e
        omega
      simp [Certificate.inner, hn]
    · rw [if_neg hp, Rat.cast_zero, zero_mul]
  change HasSum (fun e : ℤ => (Certificate.leftContribution e ((l,j,k,p),c) : ℂ) * C ^ e) _
  apply (hInj.hasSum_iff hSupport).mp
  have hm (x : InnerAngles) :
      projectedMonomialIntegrand β ((l,j,k,p), c) x =
        mult * (innerAmplitude l j k.toNat x / Y x ^ 5) := rfl
  simp_rw [hm]
  have he : (∫ x in innerBox, mult * (innerAmplitude l j k.toNat x / Y x ^ 5)) =
      mult * (∫ x in innerBox, innerAmplitude l j k.toNat x / Y x ^ 5) :=
    integral_const_mul mult (fun x => innerAmplitude l j k.toNat x / Y x ^ 5)
      (μ := volume.restrict innerBox)
  change HasSum _ ((∫ x in innerBox, mult * (innerAmplitude l j k.toNat x / Y x ^ 5)) /
    (2 * Real.pi : ℂ) ^ 3)
  rw [he, mul_div_assoc]
  refine hs.congr_fun fun n => ?_
  change (Certificate.leftContribution (p + 2 * (n : ℤ)) ((l,j,k,p), c) : ℂ) *
    C ^ (p + 2 * (n : ℤ)) = mult * (((Certificate.inner l j k.toNat n : ℚ) : ℂ) *
      (C ^ 2 / 12 ^ (5 : ℕ)) ^ n)
  simp only [Certificate.leftContribution]
  rw [show p + 2 * (n : ℤ) - p = 2 * (n : ℤ) by ring, if_pos (by omega)]
  simp only [show 2 * (n : ℤ) / 2 = n by omega, Int.toNat_of_nonneg ht]
  have hC : C ≠ 0 := circleC_ne_zero one_lt_outerRadius β
  rw [zpow_add₀ hC, div_pow, ← pow_mul, ← pow_mul,
    show -5 * (n : ℤ) = -((5 * n : ℕ) : ℤ) by push_cast; ring,
    show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring]
  simp only [Rat.cast_mul, Rat.cast_intCast, zpow_neg, zpow_natCast,
    Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
  unfold mult
  ring

private theorem hasSum_projectedList (β : ℝ) (terms : List ProjectedTerm)
    (hterms : ∀ t ∈ terms, 0 ≤ t.1.2.2.1) :
    IntegrableOn (fun x => (terms.map (fun t => projectedMonomialIntegrand β t x)).sum) innerBox ∧
    HasSum (fun e : ℤ => ((terms.map (Certificate.leftContribution e)).sum : ℂ) * outerC β ^ e)
      ((∫ x in innerBox, (terms.map (fun t => projectedMonomialIntegrand β t x)).sum) /
        (2 * Real.pi : ℂ) ^ 3) := by
  induction terms with
  | nil => simp
  | cons t terms ih =>
    obtain ⟨hI, hS⟩ := ih (fun s hs => hterms s (List.mem_cons_of_mem _ hs))
    have hIt := integrable_projectedMonomial β t
    simp only [List.map_cons, List.sum_cons]
    refine ⟨hIt.add hI, ?_⟩
    rw [integral_add hIt hI, add_div]
    refine ((hasSum_projectedMonomial β t (hterms t (List.mem_cons_self))).add hS).congr_fun fun e => ?_
    simp [add_mul]

theorem hasSum_projected_outer (β : ℝ) :
    HasSum (fun e : ℤ => (Certificate.leftCoeff e : ℂ) * outerC β ^ e)
      ((∫ x in innerBox, (Certificate.projectedTerms.map (fun t =>
        projectedMonomialIntegrand β t x)).sum) / (2 * Real.pi : ℂ) ^ 3) :=
  (hasSum_projectedList β Certificate.projectedTerms (fun t ht =>
    (Certificate.projected_support.2 t ht).2.2.2.2.1)).2

theorem projectedAngularAverage_eq :
    projectedAngularAverage = (outerAverage : ℂ) / 270 := by
  have h (β : ℝ) := (hasSum_projected_outer β).tsum_eq.symm
  unfold projectedAngularAverage
  simp_rw [h]
  have hOuter : (∫ β in Ioc (0 : ℝ) (2 * Real.pi),
      ∑' e : ℤ, (Certificate.leftCoeff e : ℂ) * outerC β ^ e) =
      (2 * Real.pi : ℂ) * ((outerAverage : ℂ) / 270) :=
    integral_certificate_outer.trans (mul_div_assoc _ _ _)
  rw [hOuter]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end Lean360
