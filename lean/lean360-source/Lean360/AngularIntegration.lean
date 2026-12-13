import Lean360.PairingDeformation
import Lean360.CircleMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter

namespace Lean360

private def angleInterval : Set ℝ := Ioc 0 (2 * Real.pi)
private noncomputable abbrev angleMeasure : Measure ℝ := volume.restrict angleInterval
private noncomputable abbrev innerMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => angleMeasure)

private theorem angularBox_measure :
    (volume : Measure Angles).restrict angularBox = Measure.pi (fun _ : Fin 4 => angleMeasure) := by
  rw [angularBox, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem integrableOn_angularBox {f : Angles → ℂ} (hf : Continuous f) :
    IntegrableOn f angularBox := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (hf.continuousOn.integrableOn_compact hK).mono_set (Set.pi_mono fun _ _ => Ioc_subset_Icc_self)

private theorem integral_angularBox_prod (i : Fin 4) (f : Angles → ℂ) :
    (∫ x in angularBox, f x) =
      ∫ p : ℝ × (Fin 3 → ℝ), f (i.insertNth p.1 p.2) ∂(angleMeasure.prod innerMeasure) := by
  rw [angularBox_measure]
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => angleMeasure) i).symm
  exact (hm.integral_comp' f).symm

private theorem integrable_angularBox_prod (i : Fin 4) {f : Angles → ℂ}
    (hf : IntegrableOn f angularBox) :
    Integrable (fun p : ℝ × (Fin 3 → ℝ) => f (i.insertNth p.1 p.2))
      (angleMeasure.prod innerMeasure) := by
  rw [IntegrableOn, angularBox_measure] at hf
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => angleMeasure) i).symm
  exact (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf

theorem integral_angularBox_iterated {f : Angles → ℂ} (hf : IntegrableOn f angularBox) :
    (∫ x in angularBox, f x) = ∫ β in angleInterval,
      ∫ x in Set.pi univ (fun _ : Fin 3 => angleInterval), f (Fin.cons β x) := by
  rw [integral_angularBox_prod 0 f, integral_prod _ (integrable_angularBox_prod 0 hf)]
  have hm : (volume : Measure (Fin 3 → ℝ)).restrict
      (Set.pi univ (fun _ : Fin 3 => angleInterval)) = innerMeasure := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hm]
  simp only [Fin.insertNth_zero, cast_eq]

private theorem angle_insert_add (i : Fin 4) (t s : ℝ) (x : Fin 3 → ℝ) :
    (i.insertNth t x : Angles) + s • coordinateVector i = i.insertNth (t + s) x := by
  funext j
  refine i.succAboveCases ?_ (fun j => ?_) j <;> simp [coordinateVector]

private theorem integral_angularBox_translate_coordinate (f : Angles → ℂ)
    (hf : Continuous f) (i : Fin 4)
    (hp : ∀ x, f (x + (2 * Real.pi) • coordinateVector i) = f x) (s : ℝ) :
    (∫ x in angularBox, f (x + s • coordinateVector i)) = ∫ x in angularBox, f x := by
  let g (x : Angles) := f (x + s • coordinateVector i)
  have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
  change (∫ x in angularBox, g x) = _
  rw [integral_angularBox_prod i g, integral_angularBox_prod i f,
    integral_prod_symm _ (integrable_angularBox_prod i (integrableOn_angularBox hg)),
    integral_prod_symm _ (integrable_angularBox_prod i (integrableOn_angularBox hf))]
  apply integral_congr_ae
  filter_upwards with x
  let a (t : ℝ) := f (i.insertNth t x)
  have ha : Function.Periodic a (2 * Real.pi) := fun t => by
    change f (i.insertNth (t + 2 * Real.pi) x) = f (i.insertNth t x)
    rw [← angle_insert_add, hp]
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  change (∫ t in angleInterval, f ((i.insertNth t x : Angles) + s • coordinateVector i)) =
    ∫ t in angleInterval, f (i.insertNth t x)
  simp_rw [angle_insert_add]
  change (∫ t in Ioc (0 : ℝ) (2 * Real.pi), a (t + s)) =
    ∫ t in Ioc (0 : ℝ) (2 * Real.pi), a t
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) s]
  simpa using ha.intervalIntegral_add_eq s 0

theorem integral_angularBox_translate (f : Angles → ℂ) (hf : Continuous f)
    (hp : ∀ i x, f (x + (2 * Real.pi) • coordinateVector i) = f x) (s : Angles) :
    (∫ x in angularBox, f (x + s)) = ∫ x in angularBox, f x := by
  classical
  have hs : (∑ i : Fin 4, s i • (coordinateVector i : Angles)) = s := by
    funext j
    simp [coordinateVector, Finset.sum_apply, Pi.single_apply]
  rw [← hs]
  generalize (Finset.univ : Finset (Fin 4)) = indices
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert i indices hi ih =>
    rw [Finset.sum_insert hi]
    let v : Angles := ∑ j ∈ indices, s j • coordinateVector j
    let g (x : Angles) := f (x + v)
    have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
    have hgP (x : Angles) : g (x + (2 * Real.pi) • coordinateVector i) = g x := by
      unfold g
      rw [add_right_comm, hp i]
    simp_rw [← add_assoc]
    exact (integral_angularBox_translate_coordinate g hg i hgP (s i)).trans ih

theorem ae_anglePoint_one_pow_six_ne_one :
    ∀ᵐ x ∂(volume.restrict angularBox), anglePoint outerRadius x 1 ^ (6 : ℕ) ≠ 1 := by
  let bad := Set.range (fun k : ℤ => (k : ℝ) * (2 * Real.pi) / 6)
  have hz : (volume : Measure ℝ) bad = 0 := Set.countable_range _ |>.measure_zero _
  have hbad : ∀ᵐ t : ℝ, t ∉ bad := compl_mem_ae_iff.2 hz
  have hv := (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin 4 => (volume : Measure ℝ)) (i := (1 : Fin 4))).eventually hbad
  rw [← volume_pi] at hv
  filter_upwards [hv.filter_mono ae_restrict_le] with x hx he
  have h : Complex.exp (((6 : ℕ) : ℂ) * (Complex.I * (x 1 : ℂ))) = 1 := by
    rw [Complex.exp_nat_mul _ 6]
    simpa [anglePoint] using he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at hi
  apply hx
  refine ⟨k, ?_⟩
  linarith

end Lean360
