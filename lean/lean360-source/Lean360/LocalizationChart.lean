import Lean360.LocalizationKernel
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Filter Set Metric
open scoped Topology

namespace Lean360

theorem tendsto_chart_radial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (chart : OpenPartialHomeomorph (Coordinates 4) (Coordinates 4))
    {r : ℝ} (hr : 0 < r) (hball : closedBall 0 r ⊆ chart.target)
    (J : Coordinates 4 → Coordinates 4 →L[ℝ] Coordinates 4) (g : Coordinates 4 → E)
    (hJ : ∀ x ∈ chart.symm '' closedBall 0 r, HasFDerivAt chart (J x) x)
    (hg : ContinuousOn g (chart.symm '' closedBall 0 r)) :
    Tendsto (fun t : ℝ =>
      ∫ x in chart.symm '' closedBall 0 r,
        (t ^ 4 * radialKernel (t • chart x)) • (|(J x).det| • g x))
      atTop (𝓝 (radialMass • g (chart.symm 0))) := by
  let B : Set (Coordinates 4) := closedBall 0 r
  let S := chart.symm '' B
  let G := B.indicator (g ∘ chart.symm)
  have hS : S ⊆ chart.source := by
    rintro x ⟨y, hy, rfl⟩
    exact chart.symm.mapsTo (hball hy)
  have hCompact : IsCompact S :=
    (isCompact_closedBall 0 r).image_of_continuousOn (chart.symm.continuousOn.mono hball)
  have hImage : chart '' S = B := by
    ext y
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
      simpa only [chart.right_inv (hball hu)] using hu
    · intro hy
      exact ⟨chart.symm y, ⟨y, hy, rfl⟩, chart.right_inv (hball hy)⟩
  have hc : ContinuousOn (g ∘ chart.symm) B :=
    hg.comp (chart.symm.continuousOn.mono hball) (fun y hy => mem_image_of_mem _ hy)
  have hG : Integrable G :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (hc.integrableOn_compact (isCompact_closedBall 0 r))
  have hnhds : B ∈ 𝓝 (0 : Coordinates 4) := closedBall_mem_nhds _ hr
  have hzero : (0 : Coordinates 4) ∈ B := mem_closedBall_self hr.le
  have hCont : ContinuousAt G 0 := by
    apply (hc 0 hzero).continuousAt hnhds |>.congr
    filter_upwards [hnhds] with y hy
    exact (Set.indicator_of_mem hy _).symm
  have hGzero : G 0 = g (chart.symm 0) := Set.indicator_of_mem hzero _
  rw [← hGzero]
  have ht := tendsto_integral_scaled_radialKernel G hG hCont
  refine ht.congr fun t => ?_
  let k (y : Coordinates 4) : ℝ := t ^ 4 * radialKernel (t • y)
  symm
  calc
    _ = ∫ x in S, |(J x).det| • (k (chart x) • (g ∘ chart.symm) (chart x)) := by
      apply setIntegral_congr_fun hCompact.measurableSet
      intro x hx
      change k (chart x) • (|(J x).det| • g x) =
        |(J x).det| • (k (chart x) • g (chart.symm (chart x)))
      rw [chart.left_inv (hS hx), smul_comm]
    _ = ∫ y in chart '' S, k y • (g ∘ chart.symm) y :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume hCompact.measurableSet
        (fun x hx => (hJ x hx).hasFDerivWithinAt) (chart.injOn.mono hS)
        (fun y => k y • (g ∘ chart.symm) y)).symm
    _ = ∫ y, k y • G y := by
      rw [hImage, ← integral_indicator isClosed_closedBall.measurableSet]
      apply integral_congr_ae
      filter_upwards with y
      change B.indicator (fun y => k y • (g ∘ chart.symm) y) y = k y • G y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy, show G y = _ from Set.indicator_of_mem hy _]
      · rw [Set.indicator_of_notMem hy, show G y = _ from Set.indicator_of_notMem hy _, smul_zero]

end Lean360
