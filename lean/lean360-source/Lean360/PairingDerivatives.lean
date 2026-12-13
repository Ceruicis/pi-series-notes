import Lean360.PairingOrientation

open Filter
open scoped Topology

namespace Lean360

attribute [local instance] continuousSMulRealComplex

theorem angle_fderiv_mul {f g : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x w = fderiv ℝ f x w * g x + f x * fderiv ℝ g x w := by
  have h := congrArg (fun L : Angles →L[ℝ] ℂ => L w) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y * g y) x w =
    f x * fderiv ℝ g x w + g x * fderiv ℝ f x w at h
  exact h.trans (by ring)

theorem angle_fderiv_sub {f g : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y - g y) x w = fderiv ℝ f x w - fderiv ℝ g x w :=
  congrArg (fun L : Angles →L[ℝ] ℂ => L w) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv

theorem angle_fderiv_const (c : ℂ) (x w : Angles) :
    fderiv ℝ (fun _ : Angles => c) x w = 0 :=
  congrArg (fun L : Angles →L[ℝ] ℂ => L w) (hasFDerivAt_const c x).fderiv

theorem angle_fderiv_div {f g : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0) :
    fderiv ℝ (fun y => f y / g y) x w =
      (fderiv ℝ f x w * g x - f x * fderiv ℝ g x w) / g x ^ 2 := by
  let v (y : Angles) := f y / g y
  have hv : DifferentiableAt ℝ v x := by
    have h := hf.mul (hg.inv hn)
    simpa only [v, div_eq_mul_inv] using h
  have he : (fun y => v y * g y) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with y hy
    exact div_mul_cancel₀ _ hy
  have h := angle_fderiv_mul (w := w) hv hg
  rw [he.fderiv_eq] at h
  change fderiv ℝ f x w = fderiv ℝ v x w * g x + (f x / g x) * fderiv ℝ g x w at h
  change fderiv ℝ v x w = _
  have h₁ : fderiv ℝ v x w = (fderiv ℝ f x w - (f x / g x) * fderiv ℝ g x w) / g x :=
    (eq_div_iff hn).2 (eq_sub_of_add_eq h.symm)
  rw [h₁]
  field_simp

noncomputable def angularSlope (x : Angles) : ℂ :=
  let q := anglePoint outerRadius x 0
  (q - 1) / (q + 1)

noncomputable def reciprocalSlope (x : Angles) : ℂ :=
  ((anglePoint outerRadius x 1 + 1) * anglePoint outerRadius x 2) / (angleData outerRadius x).A

private theorem fderiv_circleA (x w : Angles) :
    fderiv ℝ (fun y => (angleData outerRadius y).A) x w =
      (w 0 : ℂ) * Complex.I * (angleData outerRadius x).A * angularSlope x := by
  let q := fun y : Angles => anglePoint outerRadius y 0
  have hq : DifferentiableAt ℝ q x := differentiableAt_angle x 0
  have hq₀ : q x ≠ 0 := angle_nonzero x 0
  have hq₁ : q x + 1 ≠ 0 := by
    intro h
    have hh := norm_anglePoint_outer x
    change ‖q x‖ = outerRadius at hh
    rw [eq_neg_of_add_eq_zero_left h] at hh
    norm_num [outerRadius] at hh
  have hi := angle_fderiv_div (x := x) (w := w) (f := fun _ => (1 : ℂ)) (g := q)
    (differentiableAt_const _) hq hq₀
  rw [angle_fderiv_const, zero_mul, zero_sub] at hi
  have hd := ((differentiableAt_const (c := (2 : ℂ))).hasFDerivAt.add hq.hasFDerivAt).add
    ((hq.inv hq₀).hasFDerivAt)
  have h := congrArg (fun L : Angles →L[ℝ] ℂ => L w) hd.fderiv
  change fderiv ℝ (fun y => (angleData outerRadius y).A) x w =
      fderiv ℝ (fun _ : Angles => (2 : ℂ)) x w + fderiv ℝ q x w +
        fderiv ℝ (fun y => (q y)⁻¹) x w at h
  rw [angle_fderiv_const, zero_add] at h
  have hqi (y : Angles) : ((q y)⁻¹ : ℂ) = 1 / q y := (one_div _).symm
  rw [funext hqi] at h
  rw [h, hi]
  have hqD : fderiv ℝ q x w = (w 0 : ℂ) * Complex.I * q x := fderiv_angle_apply x w 0
  rw [hqD]
  change _ = (w 0 : ℂ) * Complex.I * circleA (q x) * ((q x - 1) / (q x + 1))
  rw [circleA_eq_sq_div hq₀]
  field_simp [hq₀, hq₁]
  ring

theorem differentiableAt_pairingA (x : Angles) :
    DifferentiableAt ℝ (fun y => (angleData outerRadius y).A) x := by
  change DifferentiableAt ℝ (fun y => circleA (anglePoint outerRadius y 0)) x
  have hq := differentiableAt_angle x 0
  unfold circleA
  fun_prop (disch := exact angle_nonzero x 0)

theorem differentiableAt_pairingU (x : Angles) :
    DifferentiableAt ℝ (fun y => (angleData outerRadius y).U) x := by
  change DifferentiableAt ℝ (fun y => (angleData outerRadius y).A ^ 2 /
    (anglePoint outerRadius y 1 * anglePoint outerRadius y 2 ^ 2)) x
  have hA := differentiableAt_pairingA x
  have hr := differentiableAt_angle x 1
  have hu := differentiableAt_angle x 2
  simp only [div_eq_mul_inv]
  fun_prop (disch := exact mul_ne_zero (angle_nonzero x 1) (pow_ne_zero _ (angle_nonzero x 2)))

theorem differentiableAt_pairingH (x : Angles) :
    DifferentiableAt ℝ (fun y => (angleData outerRadius y).h) x := by
  change DifferentiableAt ℝ (fun y => (anglePoint outerRadius y 1 - 1) * anglePoint outerRadius y 2 /
    (angleData outerRadius y).A) x
  have hA := differentiableAt_pairingA x
  have hr := differentiableAt_angle x 1
  have hu := differentiableAt_angle x 2
  simp only [div_eq_mul_inv]
  fun_prop (disch := exact angle_A_ne_zero x)

theorem angle_fderiv_sq {f : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => f y ^ 2) x w = 2 * f x * fderiv ℝ f x w := by
  simp_rw [pow_two, angle_fderiv_mul hf hf]
  ring

theorem angle_fderiv_add {f g : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y + g y) x w = fderiv ℝ f x w + fderiv ℝ g x w :=
  congrArg (fun L : Angles →L[ℝ] ℂ => L w) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

theorem pairing_B_eq_sub (x : Angles) :
    (angleData outerRadius x).B = 4 - (angleData outerRadius x).A :=
  eq_sub_of_add_eq' (circleA_add_circleB (anglePoint outerRadius x 0))

theorem differentiableAt_pairingB (x : Angles) :
    DifferentiableAt ℝ (fun y => (angleData outerRadius y).B) x := by
  simp_rw [pairing_B_eq_sub]
  exact (differentiableAt_const _).sub (differentiableAt_pairingA x)

theorem angle_B_ne_zero (x : Angles) : (angleData outerRadius x).B ≠ 0 := by
  let q := anglePoint outerRadius x 0
  have hq : q ≠ 0 := angle_nonzero x 0
  have hh : q ≠ 1 := by
    intro h
    have hn := norm_anglePoint_outer x
    change ‖q‖ = outerRadius at hn
    rw [h] at hn
    norm_num [outerRadius] at hn
  change circleB q ≠ 0
  have eq : circleB q = -((q - 1) ^ 2) / q := by unfold circleB; field_simp; ring
  rw [eq]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hh))) hq

theorem angle_U_ne_zero (x : Angles) : (angleData outerRadius x).U ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (angle_A_ne_zero x))
    (mul_ne_zero (angle_nonzero x 1) (pow_ne_zero _ (angle_nonzero x 2)))

theorem angle_fderiv_B (x w : Angles) :
    fderiv ℝ (fun y => (angleData outerRadius y).B) x w =
      -fderiv ℝ (fun y => (angleData outerRadius y).A) x w := by
  simp_rw [pairing_B_eq_sub, angle_fderiv_sub (differentiableAt_const _) (differentiableAt_pairingA x),
    angle_fderiv_const, zero_sub]

private theorem fderiv_pairingU (x w : Angles) :
    let p := angleData outerRadius x
    fderiv ℝ (fun y => (angleData outerRadius y).U) x w =
      (2 * p.U / p.A) * fderiv ℝ (fun y => (angleData outerRadius y).A) x w -
        p.U * Complex.I * ((w 1 : ℂ) + 2 * (w 2 : ℂ)) := by
  let a (y : Angles) := (angleData outerRadius y).A
  let r (y : Angles) := anglePoint outerRadius y 1
  let u (y : Angles) := anglePoint outerRadius y 2
  have ha := differentiableAt_pairingA x
  have hr := differentiableAt_angle x 1
  have hu := differentiableAt_angle x 2
  have hr₀ : r x ≠ 0 := angle_nonzero x 1
  have hu₀ : u x ≠ 0 := angle_nonzero x 2
  have ha₀ : a x ≠ 0 := angle_A_ne_zero x
  change fderiv ℝ (fun y => a y ^ 2 / (r y * u y ^ 2)) x w =
    (2 * (a x ^ 2 / (r x * u x ^ 2)) / a x) * fderiv ℝ a x w -
      (a x ^ 2 / (r x * u x ^ 2)) * Complex.I * ((w 1 : ℂ) + 2 * (w 2 : ℂ))
  rw [angle_fderiv_div (f := fun y => a y ^ 2) (g := fun y => r y * u y ^ 2)
      (ha.pow 2) (hr.mul (hu.pow 2)) (mul_ne_zero hr₀ (pow_ne_zero _ hu₀)),
    angle_fderiv_mul (f := r) (g := fun y => u y ^ 2) hr (hu.pow 2),
    angle_fderiv_sq (f := a) ha, angle_fderiv_sq (f := u) hu]
  rw [show fderiv ℝ r x w = (w 1 : ℂ) * Complex.I * r x from fderiv_angle_apply x w 1,
    show fderiv ℝ u x w = (w 2 : ℂ) * Complex.I * u x from fderiv_angle_apply x w 2]
  field_simp

private theorem fderiv_pairingH (x w : Angles) :
    let p := angleData outerRadius x
    fderiv ℝ (fun y => (angleData outerRadius y).h) x w =
      -(p.h / p.A) * fderiv ℝ (fun y => (angleData outerRadius y).A) x w +
        Complex.I * ((w 1 : ℂ) * anglePoint outerRadius x 1 * anglePoint outerRadius x 2 / p.A +
          (w 2 : ℂ) * p.h) := by
  let a (y : Angles) := (angleData outerRadius y).A
  let r (y : Angles) := anglePoint outerRadius y 1
  let u (y : Angles) := anglePoint outerRadius y 2
  have ha := differentiableAt_pairingA x
  have hr := differentiableAt_angle x 1
  have hu := differentiableAt_angle x 2
  have ha₀ : a x ≠ 0 := angle_A_ne_zero x
  change fderiv ℝ (fun y => (r y - 1) * u y / a y) x w =
    -(((r x - 1) * u x / a x) / a x) * fderiv ℝ a x w +
      Complex.I * ((w 1 : ℂ) * r x * u x / a x + (w 2 : ℂ) * ((r x - 1) * u x / a x))
  rw [angle_fderiv_div (f := fun y => (r y - 1) * u y) (g := a)
      ((hr.sub_const 1).mul hu) ha ha₀,
    angle_fderiv_mul (f := fun y => r y - 1) (hr.sub_const 1) hu,
    angle_fderiv_sub (g := fun _ => (1 : ℂ)) hr (differentiableAt_const _),
    angle_fderiv_const, sub_zero]
  rw [show fderiv ℝ r x w = (w 1 : ℂ) * Complex.I * r x from fderiv_angle_apply x w 1,
    show fderiv ℝ u x w = (w 2 : ℂ) * Complex.I * u x from fderiv_angle_apply x w 2]
  field_simp
  ring

noncomputable def coordinateJacobian (x : Angles) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    (let w := coordinateVector i
     ![fderiv ℝ (fun y => (angleData outerRadius y).A) x w,
       fderiv ℝ (fun y => (angleData outerRadius y).U) x w,
       fderiv ℝ (fun y => (angleData outerRadius y).h) x w,
       fderiv ℝ (fun y => (angleData outerRadius y).v) x w]) j

set_option maxRecDepth 4096 in
theorem coordinateJacobian_det (x : Angles) :
    (coordinateJacobian x).det =
      (angleData outerRadius x).A * angularSlope x * (angleData outerRadius x).U *
        (angleData outerRadius x).v * reciprocalSlope x := by
  let p := angleData outerRadius x
  let d₀ := p.A * angularSlope x
  let a := anglePoint outerRadius x 1 * anglePoint outerRadius x 2 / p.A
  have hc : coordinateJacobian x =
      ![![Complex.I * d₀, (2 * p.U / p.A) * (Complex.I * d₀),
          -(p.h / p.A) * (Complex.I * d₀), 0],
        ![0, -Complex.I * p.U, Complex.I * a, 0],
        ![0, -2 * Complex.I * p.U, Complex.I * p.h, 0],
        ![0, 0, 0, Complex.I * p.v]] := by
    apply Matrix.ext
    intro i j
    have he (w : Angles) : fderiv ℝ (fun y => (angleData outerRadius y).v) x w =
        (w 3 : ℂ) * Complex.I * p.v := fderiv_angle_apply x w 3
    simp only [coordinateJacobian, Matrix.of_apply, fderiv_pairingU, fderiv_pairingH,
      fderiv_circleA, he]
    fin_cases i <;> fin_cases j <;> simp [coordinateVector, p, d₀, a, mul_assoc] <;> ring
  rw [hc, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three]
  have hs : 2 * a - p.h = reciprocalSlope x := by
    unfold reciprocalSlope a p
    change 2 * (anglePoint outerRadius x 1 * anglePoint outerRadius x 2 /
      circleA (anglePoint outerRadius x 0)) -
      ((anglePoint outerRadius x 1 - 1) * anglePoint outerRadius x 2 /
        circleA (anglePoint outerRadius x 0)) =
      (anglePoint outerRadius x 1 + 1) * anglePoint outerRadius x 2 /
        circleA (anglePoint outerRadius x 0)
    ring
  rw [← hs]
  have hi : Complex.I ^ (4 : ℕ) = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num
  dsimp [p, d₀]
  ring_nf
  rw [hi]
  ring

private theorem angle_outer_add_one_ne_zero (x : Angles) :
    anglePoint outerRadius x 0 + 1 ≠ 0 := by
  intro h
  have hn := norm_anglePoint_outer x
  rw [eq_neg_of_add_eq_zero_left h] at hn
  norm_num [outerRadius] at hn

theorem angularSlope_sq (x : Angles) :
    angularSlope x ^ 2 = -((angleData outerRadius x).B / (angleData outerRadius x).A) := by
  let q := anglePoint outerRadius x 0
  have hq : q ≠ 0 := angle_nonzero x 0
  have hq₁ : q + 1 ≠ 0 := angle_outer_add_one_ne_zero x
  change ((q - 1) / (q + 1)) ^ 2 = -(circleB q / circleA q)
  rw [circleA_eq_sq_div hq]
  have hB : circleB q = -((q - 1) ^ 2) / q := by unfold circleB; field_simp; ring
  rw [hB]
  field_simp

theorem reciprocalSlope_sq (x : Angles) :
    reciprocalSlope x ^ 2 = (angleData outerRadius x).σ := by
  let p := angleData outerRadius x
  let r := anglePoint outerRadius x 1
  let u := anglePoint outerRadius x 2
  have hu : u ≠ 0 := angle_nonzero x 2
  have hr : r ≠ 0 := angle_nonzero x 1
  have ha : p.A ≠ 0 := angle_A_ne_zero x
  change ((r + 1) * u / p.A) ^ 2 =
    ((r - 1) * u / p.A) ^ 2 + 4 / (p.A ^ 2 / (r * u ^ 2))
  field_simp
  ring

private theorem differentiableAt_angularSlope (x : Angles) :
    DifferentiableAt ℝ angularSlope x := by
  have hq := differentiableAt_angle x 0
  have hd := (hq.add_const (1 : ℂ)).inv (angle_outer_add_one_ne_zero x)
  simpa only [angularSlope, div_eq_mul_inv] using (hq.sub_const (1 : ℂ)).mul hd

private theorem differentiableAt_reciprocalSlope (x : Angles) :
    DifferentiableAt ℝ reciprocalSlope x := by
  have hr := differentiableAt_angle x 1
  have hu := differentiableAt_angle x 2
  have ha := (differentiableAt_pairingA x).inv (angle_A_ne_zero x)
  simpa only [reciprocalSlope, div_eq_mul_inv] using ((hr.add_const (1 : ℂ)).mul hu).mul ha

private theorem angularSlope_ne_zero (x : Angles) : angularSlope x ≠ 0 := by
  have h : angularSlope x ^ 2 ≠ 0 := by
    rw [angularSlope_sq]
    exact neg_ne_zero.mpr (div_ne_zero (angle_B_ne_zero x) (angle_A_ne_zero x))
  exact fun he => h (by simp [he])

private theorem angle_fderiv_neg {f : Angles → ℂ} {x w : Angles}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => -f y) x w = -fderiv ℝ f x w :=
  congrArg (fun L : Angles →L[ℝ] ℂ => L w) (hf.hasFDerivAt.neg).fderiv

private theorem fderiv_angularSlope (x w : Angles) :
    let p := angleData outerRadius x
    fderiv ℝ angularSlope x w = angularSlope x *
      (-2 / (p.A * p.B)) * fderiv ℝ (fun y => (angleData outerRadius y).A) x w := by
  let a (y : Angles) := (angleData outerRadius y).A
  let b (y : Angles) := (angleData outerRadius y).B
  let D := fderiv ℝ a x w
  let s := angularSlope x
  have ha := differentiableAt_pairingA x
  have hb := differentiableAt_pairingB x
  have ha₀ : a x ≠ 0 := angle_A_ne_zero x
  have hb₀ : b x ≠ 0 := angle_B_ne_zero x
  have hδ : s ≠ 0 := angularSlope_ne_zero x
  have he : (fun y => angularSlope y ^ 2) = fun y => -(b y / a y) :=
    funext angularSlope_sq
  have h := angle_fderiv_sq (w := w) (differentiableAt_angularSlope x)
  rw [he, angle_fderiv_neg (f := fun y => b y / a y) (by
      simpa only [div_eq_mul_inv] using hb.mul (ha.inv ha₀)),
    angle_fderiv_div hb ha ha₀, angle_fderiv_B] at h
  change -((-D * a x - b x * D) / a x ^ 2) = 2 * s * fderiv ℝ angularSlope x w at h
  have hAB : a x + b x = 4 := circleA_add_circleB (anglePoint outerRadius x 0)
  have hs : s ^ 2 = -(b x / a x) := angularSlope_sq x
  change fderiv ℝ angularSlope x w = s * (-2 / (a x * b x)) * D
  have he' : 2 * s * (s * (-2 / (a x * b x)) * D) = -((-D * a x - b x * D) / a x ^ 2) := by
    calc
      _ = s ^ 2 * (-4 / (a x * b x)) * D := by ring
      _ = 4 * D / a x ^ 2 := by rw [hs]; field_simp
      _ = _ := by rw [← hAB]; ring
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hδ) (h.symm.trans he'.symm))

private theorem fderiv_reciprocalSlope (x w : Angles) (hd : reciprocalSlope x ≠ 0) :
    let p := angleData outerRadius x
    fderiv ℝ reciprocalSlope x w =
      (p.h * fderiv ℝ (fun y => (angleData outerRadius y).h) x w -
        2 / p.U ^ 2 * fderiv ℝ (fun y => (angleData outerRadius y).U) x w) / reciprocalSlope x := by
  let h (y : Angles) := (angleData outerRadius y).h
  let u (y : Angles) := (angleData outerRadius y).U
  have hU : u x ≠ 0 := angle_U_ne_zero x
  have hh := differentiableAt_pairingH x
  have hu := differentiableAt_pairingU x
  have he : (fun y => reciprocalSlope y ^ 2) = fun y => h y ^ 2 + 4 / u y :=
    funext reciprocalSlope_sq
  have hf : DifferentiableAt ℝ (fun y => (4 : ℂ) / u y) x := by
    simpa only [div_eq_mul_inv] using (differentiableAt_const _).mul (hu.inv hU)
  have ht := angle_fderiv_sq (w := w) (differentiableAt_reciprocalSlope x)
  rw [he, angle_fderiv_add (f := fun y => h y ^ 2) (hh.pow 2) hf,
    angle_fderiv_sq (f := h) hh,
    angle_fderiv_div (f := fun _ => (4 : ℂ)) (g := u) (differentiableAt_const _) hu hU,
    angle_fderiv_const] at ht
  apply (eq_div_iff hd).2
  linear_combination -ht / 2

theorem fderiv_pairingQ (x w : Angles) (hd : reciprocalSlope x ≠ 0) :
    let p := angleData outerRadius x
    let qA := -(1 + p.U) * p.σ - 2 * p.J * p.σ / (p.A * p.B)
    let qU := -p.A * p.σ - 2 * p.J / p.U ^ 2
    fderiv ℝ (angleFunctions outerRadius).Q x w =
      (angularSlope x * reciprocalSlope x / p.σ) *
        (fderiv ℝ (fun y => (angleData outerRadius y).A) x w * qA +
         fderiv ℝ (fun y => (angleData outerRadius y).U) x w * qU +
         fderiv ℝ (fun y => (angleData outerRadius y).h) x w * (p.J * p.h) -
         fderiv ℝ (fun y => (angleData outerRadius y).v) x w * p.σ) := by
  let a (y : Angles) := (angleData outerRadius y).A
  let b (y : Angles) := (angleData outerRadius y).B
  let u (y : Angles) := (angleData outerRadius y).U
  let h (y : Angles) := (angleData outerRadius y).h
  let v (y : Angles) := (angleData outerRadius y).v
  let j (y : Angles) := b y - a y * u y - v y
  have ha := differentiableAt_pairingA x
  have hb := differentiableAt_pairingB x
  have hu := differentiableAt_pairingU x
  have hv : DifferentiableAt ℝ v x := differentiableAt_angle x 3
  have hj : DifferentiableAt ℝ j x := (hb.sub (ha.mul hu)).sub hv
  have hs := differentiableAt_angularSlope x
  have hd' := differentiableAt_reciprocalSlope x
  have ha₀ : a x ≠ 0 := angle_A_ne_zero x
  have hb₀ : b x ≠ 0 := angle_B_ne_zero x
  have hu₀ : u x ≠ 0 := angle_U_ne_zero x
  change fderiv ℝ (fun y => angularSlope y * reciprocalSlope y * j y) x w = _
  have hj' : fderiv ℝ j x w =
      -(1 + u x) * fderiv ℝ a x w - a x * fderiv ℝ u x w - fderiv ℝ v x w := by
    unfold j
    rw [angle_fderiv_sub (f := fun y => b y - a y * u y) (hb.sub (ha.mul hu)) hv,
      angle_fderiv_sub (f := b) (g := fun y => a y * u y) hb (ha.mul hu),
      angle_fderiv_mul ha hu, angle_fderiv_B]
    ring
  rw [angle_fderiv_mul (f := fun y => angularSlope y * reciprocalSlope y) (hs.mul hd') hj,
    angle_fderiv_mul hs hd', hj', fderiv_angularSlope,
    fderiv_reciprocalSlope x w hd]
  change ((angularSlope x * (-2 / (a x * b x)) * fderiv ℝ a x w) * reciprocalSlope x +
    angularSlope x * ((h x * fderiv ℝ h x w - 2 / u x ^ 2 * fderiv ℝ u x w) /
      reciprocalSlope x)) * j x +
      angularSlope x * reciprocalSlope x *
        (-(1 + u x) * fderiv ℝ a x w - a x * fderiv ℝ u x w - fderiv ℝ v x w) =
    (angularSlope x * reciprocalSlope x / (angleData outerRadius x).σ) *
    (fderiv ℝ a x w * (-(1 + u x) * (angleData outerRadius x).σ -
      2 * j x * (angleData outerRadius x).σ / (a x * b x)) +
     fderiv ℝ u x w * (-a x * (angleData outerRadius x).σ - 2 * j x / u x ^ 2) +
     fderiv ℝ h x w * (j x * h x) - fderiv ℝ v x w * (angleData outerRadius x).σ)
  rw [← reciprocalSlope_sq x]
  field_simp
  ring

end Lean360
