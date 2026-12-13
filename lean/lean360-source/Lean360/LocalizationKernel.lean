import Lean360.RadialKernel
import Mathlib.MeasureTheory.Integral.PeakFunction

open MeasureTheory Filter
open scoped Topology

namespace Lean360

private theorem norm_sq_le_squareRadius (x : Coordinates 4) : ‖x‖ ^ 2 ≤ squareRadius x := by
  have h (i : Fin 4) : x i ^ 2 ≤ squareRadius x := by
    apply Finset.single_le_sum (f := fun j => x j ^ 2)
    · exact fun j _ => sq_nonneg (x j)
    · exact Finset.mem_univ i
  have hn : ‖x‖ ≤ Real.sqrt (squareRadius x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using h i)
  calc
    ‖x‖ ^ 2 ≤ (Real.sqrt (squareRadius x)) ^ 2 := by gcongr
    _ = squareRadius x := Real.sq_sqrt (squareRadius_nonneg x)

theorem radialKernel_decay (x : Coordinates 4) (hx : x ≠ 0) :
    ‖x‖ ^ 4 * radialKernel x ≤ ‖x‖⁻¹ := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : ‖x‖ ^ 2 ≤ 1 + squareRadius x := le_trans (norm_sq_le_squareRadius x)
    (by linarith)
  have hk := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ‖x‖ ^ 2) hb
    (by norm_num : (-(5 / 2) : ℝ) ≤ 0)
  have hpow : (‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) = (‖x‖ ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hp.le]
    norm_num
    exact zpow_natCast ‖x‖ 5
  calc
    ‖x‖ ^ 4 * radialKernel x ≤ ‖x‖ ^ 4 * (‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = ‖x‖⁻¹ := by rw [hpow, pow_succ]; field_simp [hp.ne']

theorem tendsto_radialKernel_decay :
    Tendsto (fun x : Coordinates 4 => ‖x‖ ^ 4 * radialKernel x)
      (Bornology.cobounded (Coordinates 4)) (𝓝 0) := by
  have hnorm : Tendsto (fun x : Coordinates 4 => ‖x‖)
      (Bornology.cobounded (Coordinates 4)) atTop := tendsto_norm_cobounded_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hnorm) ?_ ?_
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (radialKernel_nonneg x)
  · filter_upwards [hnorm.eventually_gt_atTop 0] with x hx
    exact radialKernel_decay x (norm_pos_iff.mp hx)

noncomputable def radialMass : ℝ := 4 * Real.pi ^ 2 / 3

theorem radialMass_pos : 0 < radialMass := by unfold radialMass; positivity

theorem tendsto_integral_scaled_radialKernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Coordinates 4 → E) (hg : Integrable g) (hcont : ContinuousAt g 0) :
    Tendsto (fun t : ℝ => ∫ x : Coordinates 4, (t ^ 4 * radialKernel (t • x)) • g x)
      atTop (𝓝 (radialMass • g 0)) := by
  let φ : Coordinates 4 → ℝ := fun x => radialKernel x / radialMass
  have hφ (x) : 0 ≤ φ x := div_nonneg (radialKernel_nonneg x) radialMass_pos.le
  have hInt : (∫ x : Coordinates 4, φ x) = 1 := by
    unfold φ
    rw [integral_div, integral_radialKernel, ← radialMass, div_self radialMass_pos.ne']
  have hdecay : Tendsto (fun x : Coordinates 4 => ‖x‖ ^ 4 * φ x)
      (Bornology.cobounded (Coordinates 4)) (𝓝 0) := by
    simpa [φ, mul_div_assoc] using
      tendsto_radialKernel_decay.div_const radialMass
  have ht := tendsto_integral_comp_smul_smul_of_integrable hφ hInt
    (by simpa only [Module.finrank_fin_fun] using hdecay) hg hcont
  simp only [Module.finrank_fin_fun] at ht
  have hscaled := tendsto_const_nhds.smul ht (c := radialMass)
  apply hscaled.congr
  intro t
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_smul]
  congr 1
  dsimp [φ]
  field_simp [radialMass_pos.ne']

end Lean360
