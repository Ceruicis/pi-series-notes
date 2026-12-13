import Lean360.LocalizationChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open MeasureTheory Filter Set Metric
open scoped Topology

namespace Lean360

private theorem scaled_kernel_le {x : Coordinates 4} {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hx : δ ≤ ‖x‖) :
    t ^ 4 * radialKernel (t • x) ≤ t⁻¹ * (δ⁻¹) ^ 5 := by
  have hp : 0 < ‖x‖ := hδ.trans_le hx
  have hx' : x ≠ 0 := norm_pos_iff.mp hp
  have h := radialKernel_decay (t • x) (smul_ne_zero ht.ne' hx')
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow, mul_inv_rev] at h
  have h' : t ^ 4 * radialKernel (t • x) * ‖x‖ ^ 4 ≤ t⁻¹ * ‖x‖⁻¹ := by
    linear_combination h
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < ‖x‖ ^ 4)
  calc
    _ ≤ t⁻¹ * ‖x‖⁻¹ := h'
    _ = (t⁻¹ * (‖x‖⁻¹) ^ 5) * ‖x‖ ^ 4 := by field_simp
    _ ≤ _ := by gcongr

private theorem tendsto_scaled_on_away
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Coordinates 4 → Coordinates 4) (g : Coordinates 4 → E)
    (S : Set (Coordinates 4)) (hS : volume S < ⊤)
    {δ B : ℝ} (hδ : 0 < δ) (hf : ∀ x ∈ S, δ ≤ ‖f x‖)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ B) :
    Tendsto (fun t : ℝ => ∫ x in S, (t ^ 4 * radialKernel (t • f x)) • g x)
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖∫ x in S, (t ^ 4 * radialKernel (t • f x)) • g x‖ ≤
        t⁻¹ * ((δ⁻¹) ^ 5 * B * (volume S).toReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    calc
      _ ≤ (t⁻¹ * (δ⁻¹) ^ 5 * B) * (volume S).toReal := by
        apply norm_setIntegral_le_of_norm_le_const hS
        intro x hx
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by positivity) (radialKernel_nonneg (t • f x)))]
        exact mul_le_mul (scaled_kernel_le ht hδ (hf x hx)) (hg x hx)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlim := (tendsto_inv_atTop_zero : Tendsto (Inv.inv : ℝ → ℝ) atTop (𝓝 0)).mul_const
    ((δ⁻¹) ^ 5 * B * (volume S).toReal)
  exact squeeze_zero_norm' hbound (by simpa only [zero_mul] using hlim)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem tendsto_scaled_at_regular_zeros
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Set (Coordinates 4)) (hK : IsCompact K)
    (f : Coordinates 4 → Coordinates 4) (hf : ContDiff ℝ 1 f)
    (g : Coordinates 4 → E) (hg : Continuous g) (Z : Finset (Coordinates 4))
    (hZ : ∀ x ∈ K, f x = 0 ↔ x ∈ Z)
    (hInt : ∀ z ∈ Z, z ∈ interior K)
    (hDet : ∀ z ∈ Z, (fderiv ℝ f z).det ≠ 0) :
    Tendsto (fun t : ℝ => ∫ x in K, (t ^ 4 * radialKernel (t • f x)) • g x)
      atTop (𝓝 (∑ z ∈ Z, (radialMass / |(fderiv ℝ f z).det|) • g z)) := by
  classical
  let J := fderiv ℝ f
  have hJ : Continuous J := hf.continuous_fderiv (by norm_num)
  have hd : Continuous (fun x => (J x).det) := ContinuousLinearMap.continuous_det.comp hJ
  let D := {x | (J x).det ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun hd continuous_const
  let zd : Z → Coordinates 4 ≃L[ℝ] Coordinates 4 := fun z =>
    ((J z).toLinearMap.equivOfDetNeZero (hDet z z.property)).toContinuousLinearEquiv
  have hzD (z : Z) : HasFDerivAt f (zd z : Coordinates 4 →L[ℝ] Coordinates 4) z := by
    convert ((hf.differentiable one_ne_zero) z).hasFDerivAt using 1
  let e : Z → OpenPartialHomeomorph (Coordinates 4) (Coordinates 4) := fun z =>
    (hf.contDiffAt (x := (z : Coordinates 4))).toOpenPartialHomeomorph f (hzD z) one_ne_zero
  have he (z : Z) : (e z : Coordinates 4 → Coordinates 4) = f := rfl
  have heₛ (z : Z) : (z : Coordinates 4) ∈ (e z).source :=
    (hf.contDiffAt (x := (z : Coordinates 4))).mem_toOpenPartialHomeomorph_source (hzD z)
      one_ne_zero
  have hfz (z : Z) : f z = 0 :=
    (hZ z (interior_subset (hInt z z.property))).2 z.property
  obtain ⟨U, hU, hdisj⟩ := Z.finite_toSet.t2_separation
  have htarget (z : Z) : (0 : Coordinates 4) ∈ (e z).target := by
    rw [← hfz z, ← he z]
    exact (e z).mapsTo (heₛ z)
  have hleft (z : Z) : (e z).symm 0 = z := by
    rw [← hfz z, ← he z]
    exact (e z).left_inv (heₛ z)
  let V (z : Z) := (e z).target ∩ (e z).symm ⁻¹' (interior K ∩ U z ∩ D)
  have hV (z : Z) : V z ∈ 𝓝 (0 : Coordinates 4) := by
    apply ((e z).isOpen_inter_preimage_symm
      ((isOpen_interior.inter (hU z).2).inter hD)).mem_nhds
    exact ⟨htarget z, by exact ⟨⟨by simpa only [hleft] using hInt z z.property,
      by simpa only [hleft] using (hU z).1⟩, by simpa only [mem_preimage, hleft] using hDet z z.property⟩⟩
  choose r hr hrV using fun z => Metric.nhds_basis_closedBall.mem_iff.1 (hV z)
  let W (z : Z) := (e z).symm '' closedBall 0 (r z)
  have hr' (z : Z) : closedBall 0 (r z) ⊆ (e z).target := (hrV z).trans inter_subset_left
  have hW (z : Z) : W z ⊆ interior K ∩ U z ∩ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrV z hy).2
  have hWK (z : Z) : W z ⊆ K := fun x hx => interior_subset (hW z hx).1.1
  have hWc (z : Z) : IsCompact (W z) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((e z).symm.continuousOn.mono (hr' z))
  have hWnhds (z : Z) : W z ∈ 𝓝 (z : Coordinates 4) := by
    simpa only [hleft] using (e z).symm.image_mem_nhds (htarget z) (closedBall_mem_nhds 0 (hr z))
  have hPW : Pairwise (Function.onFun Disjoint W) := by
    intro i j hij
    exact (hdisj i.property j.property (fun h => hij (Subtype.ext h))).mono
      (fun x hx => (hW i hx).1.2) (fun x hx => (hW j hx).1.2)
  let S := ⋃ z : Z, W z
  have hSk : S ⊆ K := iUnion_subset hWK
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun z => (hWc z).measurableSet
  have hrem : K \ S ⊆ K \ interior S := sdiff_le_sdiff_left interior_subset
  have hkc : IsCompact (K \ interior S) := hK.diff isOpen_interior
  have f_ne (x : Coordinates 4) (hx : x ∈ K \ interior S) : f x ≠ 0 := by
    intro h
    let z : Z := ⟨x, (hZ x hx.1).1 h⟩
    apply hx.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hWnhds z) (subset_iUnion W z))
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K \ interior S, δ ≤ ‖f x‖ := by
    by_cases hne : (K \ interior S).Nonempty
    · obtain ⟨x, hx, hmin⟩ := hkc.exists_isMinOn hne hf.continuous.norm.continuousOn
      exact ⟨‖f x‖, norm_pos_iff.mpr (f_ne x hx), fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hOff := tendsto_scaled_on_away f g (K \ S)
    ((measure_mono diff_subset).trans_lt hK.measure_lt_top) hδ
    (fun x hx => hδf x (hrem hx)) (fun x hx => hB x hx.1)
  let g' (x : Coordinates 4) := |(J x).det|⁻¹ • g x
  have hLocal (z : Z) : Tendsto
      (fun t : ℝ => ∫ x in W z, (t ^ 4 * radialKernel (t • f x)) • g x)
      atTop (𝓝 ((radialMass / |(J z).det|) • g z)) := by
    have hc : ContinuousOn g' (W z) := (hd.abs.continuousOn.inv₀
      (fun x hx => abs_ne_zero.mpr (hW z hx).2)).smul hg.continuousOn
    have h := tendsto_chart_radial (e z) (hr z) (hr' z) J g'
      (fun x _ => (he z).symm ▸ ((hf.differentiable one_ne_zero) x).hasFDerivAt) hc
    have htgt : radialMass • g' ((e z).symm 0) = (radialMass / |(J z).det|) • g z := by
      rw [hleft, show g' z = |(J z).det|⁻¹ • g z from rfl, smul_smul, div_eq_mul_inv]
    rw [htgt] at h
    refine h.congr fun t => setIntegral_congr_fun (hWc z).measurableSet fun x hx => ?_
    change (t ^ 4 * radialKernel (t • e z x)) • (|(J x).det| • (|(J x).det|⁻¹ • g x)) =
      (t ^ 4 * radialKernel (t • f x)) • g x
    rw [he z, smul_smul |(J x).det|, mul_inv_cancel₀ (abs_ne_zero.mpr (hW z hx).2), one_smul]
  have hSAll := tendsto_finset_sum (Finset.univ : Finset Z) (fun z _ => hLocal z)
  have hlim := hSAll.add hOff
  have hsum : (∑ z : Z, (radialMass / |(J z).det|) • g z) =
      ∑ z ∈ Z, (radialMass / |(J z).det|) • g z :=
    Finset.sum_coe_sort Z (fun x => (radialMass / |(J x).det|) • g x)
  rw [add_zero, hsum] at hlim
  refine hlim.congr fun t => ?_
  let I (x : Coordinates 4) := (t ^ 4 * radialKernel (t • f x)) • g x
  have hi : Continuous I :=
    (continuous_const.mul (continuous_radialKernel.comp (continuous_const.smul hf.continuous))).smul hg
  have hIk : IntegrableOn I K := hi.continuousOn.integrableOn_compact hK
  change (∑ z : Z, ∫ x in W z, I x) + (∫ x in K \ S, I x) = ∫ x in K, I x
  have hh := integral_iUnion_fintype (μ := volume) (f := I)
    (fun z => (hWc z).measurableSet) hPW (fun z => hIk.mono_set (hWK z))
  rw [← hh, ← setIntegral_union (disjoint_sdiff_right) (hK.measurableSet.diff hSm)
    (hIk.mono_set hSk) (hIk.mono_set diff_subset), union_diff_cancel hSk]

end Lean360
