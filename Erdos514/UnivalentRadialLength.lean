module

public import Erdos514.ConformalPolarEnergy
public import Erdos514.SmoothRadialEnergy
public import Erdos514.RadialVariation
public import Erdos514.ConformalCircleAnchor
public import Erdos514.HallAngularMeasure

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos514.ShortAscent

theorem neg_polar (r φ : ℝ) :
    -(Complex.polarCoord.symm (r, φ)) =
      (r : ℂ) * Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_add_pi, Complex.sin_add_pi]
  ring

/-- Polar coordinates with the angle in `(0, 2π)`. -/
theorem polar_area_circle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ in Ioo 0 (2 * Real.pi), ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      ∫⁻ z, g z := by
  have h1 := polar_area (fun z => g (-z)) (hg.comp measurable_neg)
  rw [lintegral_neg_eq_self g] at h1
  rw [← h1]
  let F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  change ∫⁻ θ in Ioo 0 (2 * Real.pi), F θ = _
  have hF : ∀ φ : ℝ, (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      g (-(Complex.polarCoord.symm (r, φ)))) = F (φ + Real.pi) := by
    intro φ
    simp only [F, neg_polar]
  simp_rw [hF]
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self _ Real.pi]
  congr 1
  funext φ
  by_cases h : φ ∈ Ioo (-Real.pi) Real.pi
  · have h' : φ + Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_mem h', indicator_of_mem h]
  · have h' : φ + Real.pi ∉ Ioo 0 (2 * Real.pi) := fun h' =>
      h ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [indicator_of_notMem h', indicator_of_notMem h]

/-- Antiderivative for the radial energy profile. -/
theorem hasDerivAt_energyPrimitive {K r : ℝ} (hK : 1 < K) :
    HasDerivAt (fun x : ℝ => K / (2 * (K - 1)) *
        (Real.log (1 + x ^ 2) - Real.log (K + x ^ 2)))
      (r * K / ((K + r ^ 2) * (1 + r ^ 2))) r := by
  have h1 : 0 < 1 + r ^ 2 := by positivity
  have h2 : 0 < K + r ^ 2 := by nlinarith [sq_nonneg r]
  have hA : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_add (1 : ℝ))
  have hB : HasDerivAt (fun x : ℝ => K + x ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_add K)
  have h := ((hA.log h1.ne').sub (hB.log h2.ne')).const_mul (K / (2 * (K - 1)))
  convert h using 1
  have hK1 : K - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem tendsto_energyPrimitive {K : ℝ} (hK : 1 < K) :
    Tendsto (fun x : ℝ => K / (2 * (K - 1)) *
        (Real.log (1 + x ^ 2) - Real.log (K + x ^ 2))) atTop (𝓝 0) := by
  have hq : Tendsto (fun x : ℝ => (1 + x ^ 2) / (K + x ^ 2)) atTop (𝓝 1) := by
    have hden : Tendsto (fun x : ℝ => K + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ K (tendsto_pow_atTop two_ne_zero)
    have h0 : Tendsto (fun x : ℝ => (K - 1) / (K + x ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h2 : 0 < K + x ^ 2 := by nlinarith [sq_nonneg x]
    field_simp
    ring
  have hl : Tendsto (fun x : ℝ => Real.log ((1 + x ^ 2) / (K + x ^ 2))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at h
    exact h
  have := hl.const_mul (K / (2 * (K - 1)))
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards with x
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < K + x ^ 2 := by nlinarith [sq_nonneg x]
  rw [Real.log_div h1.ne' h2.ne']

theorem radial_energy_integral {K : ℝ} (hK : 2 ≤ K) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r * K / ((K + r ^ 2) * (1 + r ^ 2)))) ≤
      ENNReal.ofReal (Real.log K) := by
  have hK1 : 1 < K := by linarith
  have hnn : ∀ r ∈ Ioi (0:ℝ), 0 ≤ r * K / ((K + r ^ 2) * (1 + r ^ 2)) := by
    intro r hr
    have : 0 < r := hr
    have h2 : 0 < K + r ^ 2 := by nlinarith [sq_nonneg r]
    positivity
  have hcont : ContinuousWithinAt (fun x : ℝ => K / (2 * (K - 1)) *
      (Real.log (1 + x ^ 2) - Real.log (K + x ^ 2))) (Ici 0) 0 :=
    (hasDerivAt_energyPrimitive (r := 0) hK1).continuousAt.continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont
    (fun x _ => hasDerivAt_energyPrimitive hK1) hnn (tendsto_energyPrimitive hK1)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun x _ => hasDerivAt_energyPrimitive hK1) hnn (tendsto_energyPrimitive hK1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)), hval]
  apply ENNReal.ofReal_le_ofReal
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_one,
    zero_sub, mul_neg, sub_neg_eq_add, zero_add]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- The smooth density has plane energy at most `2π log K`. -/
theorem plane_density_energy {K : ℝ} (hK : 2 ≤ K) :
    (∫⁻ z : ℂ, ENNReal.ofReal (smoothDensity K (‖z‖ ^ 2) ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi * Real.log K) := by
  have hKp : 0 < K := by linarith
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (smoothDensity K (‖z‖ ^ 2) ^ 2)) := by
    apply Measurable.ennreal_ofReal
    unfold smoothDensity
    fun_prop
  rw [← polar_area_circle _ hm]
  have hin : ∀ θ : ℝ, (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      ENNReal.ofReal (smoothDensity K (‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ 2))
      ≤ ENNReal.ofReal (Real.log K) := by
    intro θ
    refine le_trans ?_ (radial_energy_integral hK)
    apply setLIntegral_mono' measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hr
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, ← ENNReal.ofReal_mul hr0.le]
    apply ENNReal.ofReal_le_ofReal
    unfold smoothDensity
    have h1 : 0 < 1 + r ^ 2 := by positivity
    have h2 : 0 < K + r ^ 2 := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : K ≤ K + r ^ 2 := by nlinarith [sq_nonneg r]
    have hr2 : 0 ≤ r * K ^ 2 * (1 + r ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ r * K * ((K + r ^ 2) * (1 + r ^ 2)) by positivity)]
  calc (∫⁻ θ in Ioo 0 (2 * Real.pi), ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      ENNReal.ofReal (smoothDensity K (‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ 2))
      ≤ ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (Real.log K) := lintegral_mono hin
    _ = ENNReal.ofReal (2 * Real.pi * Real.log K) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
        ← ENNReal.ofReal_mul (by positivity)]

/-- A univalent map of the unit disk, normalized at the centre and by an
omitted point of norm one. -/
structure NormalizedUnivalent (H : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ H (ball 0 1)
  inj : InjOn H (ball 0 1)
  zero : H 0 = 0
  omits : ∃ w : ℂ, ‖w‖ = 1 ∧ w ∉ H '' ball 0 1
  isOpen : ∀ r : ℝ, r < 1 → IsOpen (H '' ball 0 r)

/-- The pulled-back smooth density energy, as a function on the plane. -/
noncomputable def energyDensity (K : ℝ) (H : ℂ → ℂ) (v : ℂ) : ℝ≥0∞ :=
  (ball (0:ℂ) 1).indicator
    (fun v => ENNReal.ofReal (‖deriv H v‖ ^ 2 * smoothDensity K (‖H v‖ ^ 2) ^ 2)) v

section Normalized

variable {H : ℂ → ℂ}

theorem NormalizedUnivalent.continuousOn (hH : NormalizedUnivalent H) :
    ContinuousOn H (ball 0 1) := hH.diff.continuousOn

theorem NormalizedUnivalent.deriv_continuousOn (hH : NormalizedUnivalent H) :
    ContinuousOn (deriv H) (ball 0 1) :=
  ((hH.diff.analyticOnNhd isOpen_ball).deriv).continuousOn

theorem NormalizedUnivalent.hasDerivAt (hH : NormalizedUnivalent H) {v : ℂ}
    (hv : v ∈ ball (0:ℂ) 1) : HasDerivAt H (deriv H v) v :=
  (hH.diff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt

theorem energyDensity_measurable (hH : NormalizedUnivalent H) (K : ℝ) :
    Measurable (energyDensity K H) := by
  classical
  let H₀ : ℂ → ℂ := (ball (0:ℂ) 1).piecewise H (fun _ => 0)
  have hH₀ : Measurable H₀ :=
    ContinuousOn.measurable_piecewise hH.continuousOn continuousOn_const measurableSet_ball
  have hF : Measurable (fun v => ENNReal.ofReal
      (‖deriv H v‖ ^ 2 * smoothDensity K (‖H₀ v‖ ^ 2) ^ 2)) := by
    apply Measurable.ennreal_ofReal
    unfold smoothDensity
    have := measurable_deriv H
    fun_prop
  have heq : energyDensity K H = (ball (0:ℂ) 1).indicator (fun v => ENNReal.ofReal
      (‖deriv H v‖ ^ 2 * smoothDensity K (‖H₀ v‖ ^ 2) ^ 2)) := by
    funext v
    unfold energyDensity
    by_cases hv : v ∈ ball (0:ℂ) 1
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      simp only [H₀, piecewise_eq_of_mem _ _ _ hv]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]
  rw [heq]
  exact hF.indicator measurableSet_ball

/-- Area bound for the pulled-back energy. -/
theorem energy_le (hH : NormalizedUnivalent H) {K : ℝ} (hK : 2 ≤ K) :
    (∫⁻ v, energyDensity K H v) ≤ ENNReal.ofReal (2 * Real.pi * Real.log K) := by
  unfold energyDensity
  rw [lintegral_indicator measurableSet_ball]
  have hK0 : 0 < K := by linarith
  have h := conformal_area_budget (f := H) (v := deriv H) (s := ball 0 1) (t := univ)
    measurableSet_ball (fun z hz => (hH.hasDerivAt hz).hasDerivWithinAt) hH.inj
    (subset_univ _) (fun w => ENNReal.ofReal (smoothDensity K (‖w‖ ^ 2) ^ 2))
  rw [Measure.restrict_univ] at h
  refine le_trans (le_of_eq ?_) (h.trans (plane_density_energy hK))
  apply setLIntegral_congr_fun measurableSet_ball
  intro v _
  simp only
  rw [ENNReal.ofReal_mul (by positivity)]

/-- The circle path of radius `r`. -/
noncomputable def circlePath (H : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem circle_mem {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]
  exact hr1

theorem hasDerivAt_circlePath (hH : NormalizedUnivalent H) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (circlePath H r)
      (deriv H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) θ := by
  have hin : HasDerivAt (fun c : ℂ => (r : ℂ) * Complex.exp (c * Complex.I))
      ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) (θ : ℂ) := by
    have := ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I).cexp
    simp only [id, one_mul] at this
    exact this.const_mul _
  have h := (hH.hasDerivAt (circle_mem hr hr1 θ)).comp (θ : ℂ) hin
  exact h.comp_ofReal

theorem norm_deriv_circlePath (hH : NormalizedUnivalent H) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) (θ : ℝ) :
    ‖deriv (circlePath H r) θ‖ =
      r * ‖deriv H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  rw [(hasDerivAt_circlePath hH hr hr1 θ).deriv, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hr]
  ring

/-- The ray path in direction `u`. -/
noncomputable def rayPath (H : ℂ → ℂ) (u : ℂ) (t : ℝ) : ℂ := H ((t : ℂ) * u)

theorem ray_mem {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (t : ℂ) * u ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_mul, hu, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ht]
  exact ht1

theorem hasDerivAt_rayPath (hH : NormalizedUnivalent H) {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (rayPath H u) (deriv H ((t : ℂ) * u) * u) t := by
  have hin : HasDerivAt (fun c : ℂ => c * u) u (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const u
  exact ((hH.hasDerivAt (ray_mem hu ht ht1)).comp (t : ℂ) hin).comp_ofReal

theorem norm_deriv_rayPath (hH : NormalizedUnivalent H) {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ‖deriv (rayPath H u) t‖ = ‖deriv H ((t : ℂ) * u)‖ := by
  rw [(hasDerivAt_rayPath hH hu ht ht1).deriv, norm_mul, hu, mul_one]

end Normalized

section Circle

variable {H : ℂ → ℂ}

theorem smoothDensity_continuous_comp {K : ℝ} (hK : 0 < K) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    Continuous (fun x => smoothDensity K (f x)) := by
  unfold smoothDensity
  apply continuous_const.div
  · exact (continuous_const.add hf).mul (continuous_const.add hf).sqrt
  · intro x
    have h1 : 0 < K + f x := by linarith [hf0 x]
    have h2 : 0 < Real.sqrt (1 + f x) := Real.sqrt_pos.2 (by linarith [hf0 x])
    exact (mul_pos h1 h2).ne'

theorem smoothDensity_le_one {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    smoothDensity K s ≤ 1 := by
  unfold smoothDensity
  have h1 : 1 ≤ Real.sqrt (1 + s) := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + s by linarith)
    rwa [Real.sqrt_one] at this
  rw [div_le_one (by positivity)]
  nlinarith

theorem continuous_circlePath (hH : NormalizedUnivalent H) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) : Continuous (circlePath H r) :=
  hH.continuousOn.comp_continuous (by fun_prop) (circle_mem hr hr1)

theorem continuous_circleDeriv (hH : NormalizedUnivalent H) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) :
    Continuous (fun θ : ℝ => deriv H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
  hH.deriv_continuousOn.comp_continuous (by fun_prop) (circle_mem hr hr1)

/-- Weighted speed along the circle of radius `r`. -/
noncomputable def circleWeight (K : ℝ) (H : ℂ → ℂ) (r θ : ℝ) : ℝ :=
  smoothDensity K (‖circlePath H r θ‖ ^ 2) *
    (r * ‖deriv H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)

/-- Weighted perimeter of the image of the circle of radius `r`. -/
noncomputable def perimeter (K : ℝ) (H : ℂ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (circleWeight K H r θ)

theorem circleWeight_nonneg {K : ℝ} (hK : 0 < K) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    0 ≤ circleWeight K H r θ :=
  mul_nonneg (smoothDensity_nonneg hK (sq_nonneg _)) (mul_nonneg hr (norm_nonneg _))

theorem continuous_circleWeight (hH : NormalizedUnivalent H) {K : ℝ} (hK : 0 < K)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : Continuous (circleWeight K H r) := by
  unfold circleWeight
  exact (smoothDensity_continuous_comp hK ((continuous_circlePath hH hr hr1).norm.pow 2)
    (fun _ => sq_nonneg _)).mul (continuous_const.mul (continuous_circleDeriv hH hr hr1).norm)

theorem exp_add_two_pi (θ : ℝ) :
    Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem circleWeight_periodic (K : ℝ) (H : ℂ → ℂ) (r : ℝ) :
    Function.Periodic (circleWeight K H r) (2 * Real.pi) := by
  intro θ
  simp only [circleWeight, circlePath, exp_add_two_pi]

theorem perimeter_sq_le (hH : NormalizedUnivalent H) {K : ℝ} (hK : 0 < K) {r : ℝ}
    (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    perimeter K H r ^ 2 ≤ ENNReal.ofReal Real.pi *
      ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal r *
        energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hr1 : r < 1 := by linarith
  have hm : AEMeasurable (fun θ => ENNReal.ofReal (circleWeight K H r θ))
      (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    (continuous_circleWeight hH hK hr hr1).measurable.ennreal_ofReal.aemeasurable
  have h := lintegral_sq_le_mass_mul_energy (volume.restrict (Ioo 0 (2 * Real.pi)))
    (fun θ => ENNReal.ofReal (circleWeight K H r θ)) hm
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero] at h
  unfold perimeter
  refine h.trans ?_
  have hpt : ∀ θ : ℝ, ENNReal.ofReal (circleWeight K H r θ) ^ 2 ≤
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal r *
        energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro θ
    unfold energyDensity
    rw [indicator_of_mem (circle_mem hr hr1 θ), ← ENNReal.ofReal_pow
      (circleWeight_nonneg hK hr θ), ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold circleWeight circlePath
    set a := smoothDensity K (‖H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
    set b := ‖deriv H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
    have : 0 ≤ a ^ 2 * b ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hr2 (mul_nonneg hr this)]
  calc ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (circleWeight K H r θ) ^ 2
      ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ θ in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal r *
            energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        gcongr with θ; exact hpt θ
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

theorem energy_polar_swap (hH : NormalizedUnivalent H) (K : ℝ) :
    (∫⁻ r in Ioi (0:ℝ), ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal r *
        energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      ∫⁻ v, energyDensity K H v := by
  rw [← polar_area_circle _ (energyDensity_measurable hH K)]
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
    energyDensity K H ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
  exact measurable_fst.ennreal_ofReal.mul
    ((energyDensity_measurable hH K).comp (by fun_prop))

/-- Some circle of radius in `[1/4, 1/2]` has controlled weighted perimeter. -/
theorem exists_good_circle (hH : NormalizedUnivalent H) {K : ℝ} (hK : 2 ≤ K) :
    ∃ r ∈ Icc (1 / 4 : ℝ) (1 / 2),
      perimeter K H r ^ 2 ≤ ENNReal.ofReal (8 * Real.pi ^ 2 * Real.log K + 4) := by
  have hK0 : 0 < K := by linarith
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  by_contra hcon
  push Not at hcon
  let I : ℝ → ℝ≥0∞ := fun r => ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal r *
    energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hlow : ∀ r ∈ Icc (1 / 4 : ℝ) (1 / 2),
      ENNReal.ofReal (8 * Real.pi ^ 2 * Real.log K + 4) ≤ ENNReal.ofReal Real.pi * I r :=
    fun r hr => (hcon r hr).le.trans
      (perimeter_sq_le hH hK0 (by linarith [hr.1]) hr.2)
  have htot : (∫⁻ r in Icc (1 / 4 : ℝ) (1 / 2), I r) ≤
      ENNReal.ofReal (2 * Real.pi * Real.log K) := by
    refine le_trans (lintegral_mono_set ?_) ((energy_polar_swap hH K).le.trans (energy_le hH hK))
    intro r hr; exact (show (0 : ℝ) < 1 / 4 by norm_num).trans_le hr.1
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Icc hlow
  rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Icc] at hint
  have h2 : ENNReal.ofReal (8 * Real.pi ^ 2 * Real.log K + 4) * ENNReal.ofReal (1 / 2 - 1 / 4)
      ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal (2 * Real.pi * Real.log K) :=
    hint.trans (by gcongr)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  nlinarith [Real.pi_pos]

end Circle

section Central

variable {H : ℂ → ℂ}

/-- The fixed central parameter `K₀ = e^{1500}`. -/
noncomputable def centralK : ℝ := Real.exp 1500

theorem centralK_ge : 2 ≤ centralK := by
  unfold centralK
  have := Real.add_one_le_exp (1500 : ℝ)
  linarith

theorem log_centralK : Real.log centralK = 1500 := by
  unfold centralK; exact Real.log_exp _

theorem exists_short_circle (hH : NormalizedUnivalent H) :
    ∃ r ∈ Icc (1 / 4 : ℝ) (1 / 2), perimeter centralK H r ≠ ⊤ ∧
      (perimeter centralK H r).toReal < 375 := by
  obtain ⟨r, hr, hp⟩ := exists_good_circle hH centralK_ge
  rw [log_centralK] at hp
  have hne : perimeter centralK H r ≠ ⊤ := by
    intro h
    rw [h] at hp
    simp at hp
  refine ⟨r, hr, hne, ?_⟩
  set p := (perimeter centralK H r).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_pow hp0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hp
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

theorem circle_small (hH : NormalizedUnivalent H) {r : ℝ} (hr : r ∈ Icc (1 / 4 : ℝ) (1 / 2))
    (_hne : perimeter centralK H r ≠ ⊤) (hp : (perimeter centralK H r).toReal < 375) :
    ∀ v ∈ sphere (0:ℂ) r, ‖H v‖ ^ 2 < centralK := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := by linarith [hr.2]
  have hK0 : 0 < centralK := by linarith [centralK_ge]
  obtain ⟨w, hw1, hwH⟩ := hH.omits
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hc : IsClosed (H '' closedBall 0 r) :=
    ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn
      (hH.continuousOn.mono hsub)).isClosed
  obtain ⟨z, hz, v0, hv0, rfl⟩ := image_sphere_anchor (hH.isOpen r hr1) hc
    (convex_closedBall (0:ℂ) 1).isPreconnected
    ⟨0, mem_closedBall_self zero_le_one, 0, mem_ball_self hr0, hH.zero⟩
    ⟨w, by simp [mem_closedBall, hw1], fun ⟨v, hv, hvw⟩ => hwH ⟨v, hsub hv, hvw⟩⟩
  intro v1 hv1
  by_contra hbig
  push Not at hbig
  have hn0 : ‖v0‖ = r := by simpa using hv0
  have hn1 : ‖v1‖ = r := by simpa using hv1
  set α := Complex.arg v0
  set β := toIcoMod Real.two_pi_pos α (Complex.arg v1)
  have hαβ := toIcoMod_mem_Ico Real.two_pi_pos α (Complex.arg v1)
  have hpα : circlePath H r α = H v0 := by
    unfold circlePath
    congr 1
    have := Complex.norm_mul_exp_arg_mul_I v0
    rw [hn0] at this
    exact this
  have hpβ : circlePath H r β = H v1 := by
    unfold circlePath
    congr 1
    have hdiff := self_sub_toIcoMod_eq_mul Real.two_pi_pos α (Complex.arg v1)
    have hb : (β : ℂ) * Complex.I = (Complex.arg v1 : ℂ) * Complex.I -
        ((toIcoDiv Real.two_pi_pos α (Complex.arg v1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : (β : ℝ) = Complex.arg v1 - (toIcoDiv Real.two_pi_pos α (Complex.arg v1) : ℝ) *
          (2 * Real.pi) := by linarith
      rw [this]; push_cast; ring
    rw [hb, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have := Complex.norm_mul_exp_arg_mul_I v1
    rw [hn1] at this
    exact this
  have heq : (fun θ => smoothDensity centralK (‖circlePath H r θ‖ ^ 2) *
      ‖deriv (circlePath H r) θ‖) = circleWeight centralK H r := by
    funext θ
    rw [norm_deriv_circlePath hH hr0.le hr1]
    rfl
  have hcw := continuous_circleWeight hH hK0 hr0.le hr1
  have hlog10 : 2 * Real.log 10 ≤ Real.log centralK := by
    rw [log_centralK]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
    linarith
  have hcross := weighted_crossing (p := circlePath H r) hαβ.1 (by linarith [centralK_ge])
    (continuous_circlePath hH hr0.le hr1).continuousOn
    (fun θ _ => (hasDerivAt_circlePath hH hr0.le hr1 θ).differentiableAt.differentiableWithinAt)
    (by
      rw [hpα]
      have hz' : ‖H v0‖ ≤ 1 := by simpa [mem_closedBall] using hz
      nlinarith [norm_nonneg (H v0)])
    (by rw [hpβ]; exact hbig) hlog10
    (by rw [heq]; exact hcw.intervalIntegrable _ _)
  rw [heq, log_centralK] at hcross
  have hnn : ∀ θ, 0 ≤ circleWeight centralK H r θ := circleWeight_nonneg hK0 hr0.le
  have h1 : (∫ θ in α..β, circleWeight centralK H r θ) ≤
      ∫ θ in α..α + 2 * Real.pi, circleWeight centralK H r θ :=
    intervalIntegral.integral_mono_interval le_rfl hαβ.1 hαβ.2.le
      (ae_of_all _ (fun θ => hnn θ)) (hcw.intervalIntegrable _ _)
  have h2 : (∫ θ in α..α + 2 * Real.pi, circleWeight centralK H r θ) =
      (perimeter centralK H r).toReal := by
    rw [(circleWeight_periodic centralK H r).intervalIntegral_add_eq α 0, zero_add,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    unfold perimeter
    rw [← ofReal_integral_eq_lintegral_ofReal (hcw.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ hnn), ENNReal.toReal_ofReal (integral_nonneg hnn)]
  linarith

/-- Central bounds: `|H| ≤ √K₀` on the disk of radius `1/4` and
`|H'| ≤ 8√K₀` on the disk of radius `1/8`. -/
theorem central_bounds (hH : NormalizedUnivalent H) :
    (∀ v ∈ closedBall (0:ℂ) (1 / 4), ‖H v‖ ≤ Real.sqrt centralK) ∧
    (∀ v ∈ closedBall (0:ℂ) (1 / 8), ‖deriv H v‖ ≤ 8 * Real.sqrt centralK) := by
  obtain ⟨r, hr, hne, hp⟩ := exists_short_circle hH
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := by linarith [hr.2]
  have hsph := circle_small hH hr hne hp
  have hsph' : ∀ v ∈ sphere (0:ℂ) r, ‖H v‖ ≤ Real.sqrt centralK := by
    intro v hv
    have := Real.sqrt_le_sqrt (hsph v hv).le
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hmax : ∀ v ∈ closedBall (0:ℂ) (1 / 4), ‖H v‖ ≤ Real.sqrt centralK := by
    intro v hv
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) r) isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr0.ne']
      exact hH.diff.mono (closedBall_subset_ball hr1)
    · rw [frontier_ball _ hr0.ne']
      exact hsph'
    · rw [closure_ball _ hr0.ne']
      exact closedBall_subset_closedBall hr.1 hv
  refine ⟨hmax, ?_⟩
  intro v hv
  have hv' : ‖v‖ ≤ 1 / 8 := by simpa using hv
  have hcl : closedBall v (1 / 8) ⊆ closedBall (0:ℂ) (1 / 4) := by
    intro z hz
    have hz' : dist z v ≤ 1 / 8 := hz
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' z v
    rw [dist_eq_norm] at hz'
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := v) (R := 1 / 8)
    (C := Real.sqrt centralK) (by norm_num)
    (by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hH.diff.mono (hcl.trans (closedBall_subset_ball (by norm_num))))
    (fun z hz => hmax z (hcl (sphere_subset_closedBall hz)))
  calc ‖deriv H v‖ ≤ Real.sqrt centralK / (1 / 8) := h
    _ = 8 * Real.sqrt centralK := by ring

end Central

section Tail

variable {H : ℂ → ℂ}

open Classical in
/-- `H` cut off outside the unit disk (for measurability only). -/
noncomputable def cutoff (H : ℂ → ℂ) (v : ℂ) : ℂ := if v ∈ ball (0:ℂ) 1 then H v else 0

theorem measurable_cutoff (hH : NormalizedUnivalent H) : Measurable (cutoff H) := by
  classical
  have h := ContinuousOn.measurable_piecewise (f := H) (g := fun _ => (0:ℂ))
    hH.continuousOn continuousOn_const (measurableSet_ball (x := (0:ℂ)) (ε := 1))
  convert h using 1
  funext v
  by_cases hv : v ∈ ball (0:ℂ) 1 <;> simp [cutoff, Set.piecewise, hv]

theorem smoothDensity_continuousOn_comp {K : ℝ} (hK : 0 < K) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hf0 : ∀ x, 0 ≤ f x) :
    ContinuousOn (fun x => smoothDensity K (f x)) s := by
  unfold smoothDensity
  apply continuousOn_const.div
  · exact (continuousOn_const.add hf).mul (continuousOn_const.add hf).sqrt
  · intro x _
    have h1 : 0 < K + f x := by linarith [hf0 x]
    have h2 : 0 < Real.sqrt (1 + f x) := Real.sqrt_pos.2 (by linarith [hf0 x])
    exact (mul_pos h1 h2).ne'

/-- Weighted speed along the ray in direction `θ`. -/
noncomputable def rayWeight (K : ℝ) (H : ℂ → ℂ) (θ t : ℝ) : ℝ :=
  smoothDensity K (‖H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
    ‖deriv H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

noncomputable def rayWeight' (K : ℝ) (H : ℂ → ℂ) (θ t : ℝ) : ℝ :=
  smoothDensity K (‖cutoff H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
    ‖deriv H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- Weighted length of the tail `[1/8, 1)` of the ray in direction `θ`. -/
noncomputable def tailWeight (K : ℝ) (H : ℂ → ℂ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ico (1 / 8 : ℝ) 1, ENNReal.ofReal (rayWeight K H θ t)

theorem rayWeight_nonneg {K : ℝ} (hK : 0 < K) (θ t : ℝ) : 0 ≤ rayWeight K H θ t :=
  mul_nonneg (smoothDensity_nonneg hK (sq_nonneg _)) (norm_nonneg _)

theorem continuousOn_rayWeight (hH : NormalizedUnivalent H) {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    ContinuousOn (rayWeight K H θ) (Ico 0 1) := by
  have hu : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hmap : MapsTo (fun t : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Ico 0 1)
      (ball 0 1) := fun t ht => ray_mem hu ht.1 ht.2
  have hc : Continuous (fun t : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    fun_prop
  have h1 := hH.continuousOn.comp hc.continuousOn hmap
  have h2 := hH.deriv_continuousOn.comp hc.continuousOn hmap
  unfold rayWeight
  exact (smoothDensity_continuousOn_comp hK (h1.norm.pow 2) (fun _ => sq_nonneg _)).mul h2.norm

theorem tailWeight_eq (K : ℝ) (θ : ℝ) :
    tailWeight K H θ = ∫⁻ t in Ico (1 / 8 : ℝ) 1, ENNReal.ofReal (rayWeight' K H θ t) := by
  apply setLIntegral_congr_fun measurableSet_Ico
  intro t ht
  have hu : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hm := ray_mem hu (show (0:ℝ) ≤ t by linarith [ht.1]) ht.2
  simp only [rayWeight, rayWeight', cutoff, hm, ite_true]

theorem measurable_tailWeight (hH : NormalizedUnivalent H) (K : ℝ) :
    Measurable (tailWeight K H) := by
  have heq : tailWeight K H = fun θ =>
      ∫⁻ t in Ico (1 / 8 : ℝ) 1, ENNReal.ofReal (rayWeight' K H θ t) :=
    funext (fun θ => tailWeight_eq K θ)
  rw [heq]
  have hc := measurable_cutoff hH
  have hd := measurable_deriv H
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (rayWeight' K H p.1 p.2)) := by
    apply Measurable.ennreal_ofReal
    unfold rayWeight' smoothDensity
    have hmap : Measurable (fun p : ℝ × ℝ =>
        (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)) := by fun_prop
    have h1 := hc.comp hmap
    have h2 := hd.comp hmap
    simp only [Function.comp_def] at h1 h2
    fun_prop
  exact hm.lintegral_prod_right'

theorem tail_sq_le (hH : NormalizedUnivalent H) {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    tailWeight K H θ ^ 2 ≤ ENNReal.ofReal 8 * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hu : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hm : AEMeasurable (fun t => ENNReal.ofReal (rayWeight K H θ t))
      (volume.restrict (Ico (1 / 8 : ℝ) 1)) :=
    (((continuousOn_rayWeight hH hK θ).mono (Ico_subset_Ico_left (by norm_num))).aemeasurable
      measurableSet_Ico).ennreal_ofReal
  have h := lintegral_sq_le_mass_mul_energy (volume.restrict (Ico (1 / 8 : ℝ) 1))
    (fun t => ENNReal.ofReal (rayWeight K H θ t)) hm
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico] at h
  unfold tailWeight
  refine h.trans ?_
  calc ENNReal.ofReal (1 - 1 / 8) * ∫⁻ t in Ico (1 / 8 : ℝ) 1,
        ENNReal.ofReal (rayWeight K H θ t) ^ 2
      ≤ 1 * ∫⁻ t in Ico (1 / 8 : ℝ) 1, ENNReal.ofReal 8 * (ENNReal.ofReal t *
          energyDensity K H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        apply mul_le_mul' (ENNReal.ofReal_le_one.mpr (by norm_num))
        · apply setLIntegral_mono' measurableSet_Ico
          intro t ht
          have ht0 : (0:ℝ) ≤ t := by linarith [ht.1]
          unfold energyDensity
          rw [indicator_of_mem (ray_mem hu ht0 ht.2), ← ENNReal.ofReal_pow
            (rayWeight_nonneg hK θ t), ← ENNReal.ofReal_mul ht0,
            ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          unfold rayWeight
          set a := smoothDensity K (‖H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
          set b := ‖deriv H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
          have : 0 ≤ b ^ 2 * a ^ 2 := by positivity
          have h8 : 1 ≤ 8 * t := by linarith [ht.1]
          nlinarith [mul_le_mul_of_nonneg_right h8 this]
    _ ≤ _ := by
        rw [one_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact fun t (ht : t ∈ Ico (1 / 8 : ℝ) 1) => (show (0:ℝ) < t from
          lt_of_lt_of_le (by norm_num) ht.1)

theorem tail_energy (hH : NormalizedUnivalent H) {K : ℝ} (hK : 2 ≤ K) :
    (∫⁻ θ in Ioo 0 (2 * Real.pi), tailWeight K H θ ^ 2) ≤
      ENNReal.ofReal (16 * Real.pi * Real.log K) := by
  have hK0 : 0 < K := by linarith
  calc (∫⁻ θ in Ioo 0 (2 * Real.pi), tailWeight K H θ ^ 2)
      ≤ ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal 8 * ∫⁻ r in Ioi (0:ℝ),
          ENNReal.ofReal r * energyDensity K H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        lintegral_mono (fun θ => tail_sq_le hH hK0 θ)
    _ = ENNReal.ofReal 8 * ∫⁻ v, energyDensity K H v := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          polar_area_circle _ (energyDensity_measurable hH K)]
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (2 * Real.pi * Real.log K) := by
        gcongr; exact energy_le hH hK
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end Tail

section Final

variable {H : ℂ → ℂ}

theorem continuousOn_rayPath (hH : NormalizedUnivalent H) {u : ℂ} (hu : ‖u‖ = 1) :
    ContinuousOn (rayPath H u) (Ico 0 1) :=
  hH.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * u).continuousOn
    (fun t ht => ray_mem hu ht.1 ht.2)

/-- **Radial length selection for normalized univalent maps.** For every
`m > 0` there is an absolute `C(m)` such that every angular set of mass at
least `m` contains a direction whose image ray has variation at most `C(m)`. -/
theorem normalized_radial_length {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℂ → ℂ, NormalizedUnivalent H → ∀ G : Set ℝ,
      ENNReal.ofReal m ≤ HallAngularMeasure.angularVolume G →
      ∃ θ ∈ G, eVariationOn (rayPath H (Complex.exp ((θ : ℂ) * Complex.I))) (Ico 0 1) ≤
        ENNReal.ofReal C := by
  set L1 := 2 * (Real.log 2 + Real.log (1 + centralK)) + 512 * Real.pi / m + 2 with hL1
  set K1 := Real.exp L1 with hK1def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : 0 ≤ Real.log (1 + centralK) := Real.log_nonneg (by linarith [centralK_ge])
  have hpm : 0 < 512 * Real.pi / m := by positivity
  have hL1pos : 2 < L1 := by linarith
  have hK1 : 2 ≤ K1 := by have := Real.add_one_le_exp L1; linarith
  have hK1p : 0 < K1 := by linarith
  have hlogK1 : Real.log K1 = L1 := Real.log_exp L1
  have hK0 : 0 < centralK := by linarith [centralK_ge]
  set s0 := Real.sqrt centralK
  set c1 := 2 * Real.sqrt (1 + K1)
  have hs0 : 0 ≤ s0 := Real.sqrt_nonneg _
  have hc1 : 0 < c1 := by positivity
  refine ⟨8 * s0 + c1 * (s0 + L1 / 4), by positivity, ?_⟩
  intro H hH G hG
  obtain ⟨hmax, hderiv⟩ := central_bounds hH
  -- Markov selection of a direction with short weighted tail
  let Bad := {θ : ℝ | ENNReal.ofReal ((L1 / 4) ^ 2) ≤ tailWeight K1 H θ ^ 2}
  have hmk := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioo 0 (2 * Real.pi)))
    ((measurable_tailWeight hH K1).pow_const 2).aemeasurable (ENNReal.ofReal ((L1 / 4) ^ 2))
  rw [Measure.restrict_apply' measurableSet_Ioo] at hmk
  have hmk2 := hmk.trans (tail_energy hH hK1)
  rw [hlogK1] at hmk2
  have hsel : ∃ θ ∈ G, θ ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have hsub : G ∩ Ioo 0 (2 * Real.pi) ⊆ Bad ∩ Ioo 0 (2 * Real.pi) :=
      fun θ hθ => ⟨hcon θ hθ.1, hθ.2⟩
    have hGI : HallAngularMeasure.angularVolume G ≤ volume (G ∩ Ioo 0 (2 * Real.pi)) := by
      unfold HallAngularMeasure.angularVolume
      rw [Measure.restrict_apply' measurableSet_Icc]
      have hcov : G ∩ Icc 0 (2 * Real.pi) ⊆ (G ∩ Ioo 0 (2 * Real.pi)) ∪ ({0} ∪ {2 * Real.pi}) := by
        intro θ hθ
        rcases eq_or_lt_of_le hθ.2.1 with h | h
        · exact Or.inr (Or.inl h.symm)
        rcases eq_or_lt_of_le hθ.2.2 with h' | h'
        · exact Or.inr (Or.inr h')
        exact Or.inl ⟨hθ.1, h, h'⟩
      calc volume (G ∩ Icc 0 (2 * Real.pi))
          ≤ volume ((G ∩ Ioo 0 (2 * Real.pi)) ∪ ({0} ∪ {2 * Real.pi})) := measure_mono hcov
        _ ≤ volume (G ∩ Ioo 0 (2 * Real.pi)) + volume (({0} : Set ℝ) ∪ {2 * Real.pi}) :=
            measure_union_le _ _
        _ ≤ volume (G ∩ Ioo 0 (2 * Real.pi)) + (volume ({0} : Set ℝ) +
              volume ({2 * Real.pi} : Set ℝ)) := by gcongr; exact measure_union_le _ _
        _ = volume (G ∩ Ioo 0 (2 * Real.pi)) := by simp
    have hm1 : ENNReal.ofReal m ≤ volume (Bad ∩ Ioo 0 (2 * Real.pi)) :=
      hG.trans (hGI.trans (measure_mono hsub))
    have h3 : ENNReal.ofReal ((L1 / 4) ^ 2) * ENNReal.ofReal m ≤
        ENNReal.ofReal (16 * Real.pi * L1) :=
      (mul_le_mul' le_rfl hm1).trans hmk2
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hLm : 512 * Real.pi < L1 * m := by
      have : 512 * Real.pi / m < L1 := by linarith
      rwa [div_lt_iff₀ hm] at this
    nlinarith [Real.pi_pos]
  obtain ⟨θ, hθG, hθB⟩ := hsel
  have htail : tailWeight K1 H θ < ENNReal.ofReal (L1 / 4) := by
    by_contra h
    push Not at h
    apply hθB
    change ENNReal.ofReal ((L1 / 4) ^ 2) ≤ tailWeight K1 H θ ^ 2
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left₀ zero_le h 2
  refine ⟨θ, hθG, ?_⟩
  set u := Complex.exp ((θ : ℂ) * Complex.I) with hudef
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * u‖ = t := fun t ht => by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have hrw : ∀ t ∈ Ico (0:ℝ) 1, smoothDensity K1 (‖rayPath H u t‖ ^ 2) *
      ‖deriv (rayPath H u) t‖ = rayWeight K1 H θ t := by
    intro t ht
    rw [norm_deriv_rayPath hH hu ht.1 ht.2]
    rfl
  have hcw := continuousOn_rayWeight hH hK1p θ
  -- the ray never reaches modulus `√K1` on the tail
  have hgood : ∀ b ∈ Ico (1 / 8 : ℝ) 1, ‖rayPath H u b‖ ^ 2 < K1 := by
    intro b hb
    by_contra hbig
    push Not at hbig
    have hsubI : Icc (1 / 8 : ℝ) b ⊆ Ico 0 1 := fun t ht => ⟨by linarith [ht.1], by
      linarith [ht.2, hb.2]⟩
    have hcross := weighted_crossing_of_start_le (p := rayPath H u) (S := centralK) hb.1
      (by linarith) ((continuousOn_rayPath hH hu).mono hsubI)
      (fun t ht => (hasDerivAt_rayPath hH hu (by linarith [ht.1]) (by linarith [ht.2, hb.2])
        ).differentiableAt.differentiableWithinAt)
      (by
        have h8 : (((1 / 8 : ℝ)) : ℂ) * u ∈ closedBall (0:ℂ) (1 / 4) := by
          rw [mem_closedBall, dist_zero_right, hnorm _ (by norm_num)]; norm_num
        have := hmax _ h8
        have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        rw [Real.sq_sqrt hK0.le] at h2
        exact h2)
      hbig (by rw [hlogK1]; linarith)
      (((hcw.mono hsubI).congr (fun t ht => hrw t (hsubI ht))).intervalIntegrable_of_Icc hb.1)
    rw [intervalIntegral.integral_congr (fun t ht => hrw t (hsubI (by
      rwa [uIcc_of_le hb.1] at ht))), hlogK1,
      intervalIntegral.integral_of_le hb.1] at hcross
    have hint : IntegrableOn (rayWeight K1 H θ) (Ioc (1 / 8) b) :=
      ((hcw.mono hsubI).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h1 : ENNReal.ofReal (∫ t in Ioc (1 / 8) b, rayWeight K1 H θ t) ≤ tailWeight K1 H θ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (rayWeight_nonneg hK1p θ))]
      exact lintegral_mono_set (fun t ht => ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩)
    have h2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0:ℝ) < L1 / 4)).mp
      (lt_of_le_of_lt h1 htail)
    linarith
  -- speed bound and variation
  let B : ℝ → ℝ := fun t => 8 * s0 + c1 * rayWeight K1 H θ t
  have hBn : ∀ t, 0 ≤ B t := fun t => by
    have := rayWeight_nonneg (H := H) hK1p θ t
    positivity
  have hbound : ∀ t ∈ Ioo (0:ℝ) 1, ‖deriv (rayPath H u) t‖ ≤ B t := by
    intro t ht
    rw [norm_deriv_rayPath hH hu ht.1.le ht.2]
    have hw0 := rayWeight_nonneg (H := H) hK1p θ t
    by_cases h8 : t ≤ 1 / 8
    · have hm : (t : ℂ) * u ∈ closedBall (0:ℂ) (1 / 8) := by
        rw [mem_closedBall, dist_zero_right, hnorm t ht.1.le]; exact h8
      have := hderiv _ hm
      change _ ≤ 8 * s0 + c1 * rayWeight K1 H θ t
      nlinarith
    · push Not at h8
      have hg := hgood t ⟨h8.le, ht.2⟩
      have hlow := density_lower_on_disk hK1p (sq_nonneg ‖rayPath H u t‖) hg.le
      have hsq : 0 < Real.sqrt (1 + K1) := Real.sqrt_pos.2 (by linarith)
      have hkey : ‖deriv H ((t : ℂ) * u)‖ ≤ c1 * rayWeight K1 H θ t := by
        unfold rayWeight
        change ‖deriv H ((t : ℂ) * u)‖ ≤ 2 * Real.sqrt (1 + K1) *
          (smoothDensity K1 (‖rayPath H u t‖ ^ 2) * ‖deriv H ((t : ℂ) * u)‖)
        have hle : 1 ≤ 2 * Real.sqrt (1 + K1) * smoothDensity K1 (‖rayPath H u t‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 * Real.sqrt (1 + K1) by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith [norm_nonneg (deriv H ((t : ℂ) * u))]
      change _ ≤ 8 * s0 + c1 * rayWeight K1 H θ t
      linarith
  have hwfin : (∫⁻ t in Ico (1 / 8 : ℝ) 1, ENNReal.ofReal (rayWeight K1 H θ t)) < ⊤ :=
    lt_trans htail ENNReal.ofReal_lt_top
  have hwint : IntegrableOn (rayWeight K1 H θ) (Ico 0 1) := by
    rw [← Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ 1 / 8 by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num)]
    refine IntegrableOn.union ?_ ?_
    · exact ((hcw.mono (Icc_subset_Ico_right (by norm_num))).integrableOn_Icc).mono_set
        Ico_subset_Icc_self
    · refine ⟨(hcw.mono (Ico_subset_Ico_left (by norm_num))).aestronglyMeasurable
        measurableSet_Ico, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (rayWeight_nonneg hK1p θ))).mpr hwfin
  have hBint : IntegrableOn B (Ico 0 1) :=
    (integrableOn_const (by simp)).add (hwint.const_mul c1)
  have hvar := variation_le_lintegral_speed (p := rayPath H u) (B := B)
    (continuousOn_rayPath hH hu) hBint hBn
    (fun t ht => (hasDerivAt_rayPath hH hu ht.1.le ht.2).differentiableAt.hasDerivAt) hbound
  refine hvar.trans ?_
  -- integrate the speed bound
  have hinner : (∫⁻ t in Ico (0:ℝ) (1 / 8), ENNReal.ofReal (rayWeight K1 H θ t)) ≤
      ENNReal.ofReal s0 := by
    calc (∫⁻ t in Ico (0:ℝ) (1 / 8), ENNReal.ofReal (rayWeight K1 H θ t))
        ≤ ∫⁻ t in Ico (0:ℝ) (1 / 8), ENNReal.ofReal (8 * s0) := by
          apply setLIntegral_mono' measurableSet_Ico
          intro t ht
          apply ENNReal.ofReal_le_ofReal
          have hm : (t : ℂ) * u ∈ closedBall (0:ℂ) (1 / 8) := by
            rw [mem_closedBall, dist_zero_right, hnorm t ht.1]; exact ht.2.le
          have hd := hderiv _ hm
          have hρ := smoothDensity_le_one hK1p (sq_nonneg ‖H ((t : ℂ) * u)‖)
          have hρ0 := smoothDensity_nonneg hK1p (sq_nonneg ‖H ((t : ℂ) * u)‖)
          unfold rayWeight
          rw [← hudef]
          nlinarith [norm_nonneg (deriv H ((t : ℂ) * u))]
      _ = ENNReal.ofReal s0 := by
          rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsplit : (∫⁻ t in Ico (0:ℝ) 1, ENNReal.ofReal (rayWeight K1 H θ t)) ≤
      ENNReal.ofReal s0 + ENNReal.ofReal (L1 / 4) := by
    rw [← Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ 1 / 8 by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num)]
    exact (lintegral_union_le _ _ _).trans (add_le_add hinner htail.le)
  calc (∫⁻ t in Ico (0:ℝ) 1, ENNReal.ofReal (B t))
      = ∫⁻ t in Ico (0:ℝ) 1, (ENNReal.ofReal (8 * s0) +
          ENNReal.ofReal c1 * ENNReal.ofReal (rayWeight K1 H θ t)) := by
        apply setLIntegral_congr_fun measurableSet_Ico
        intro t _
        have := rayWeight_nonneg (H := H) hK1p θ t
        simp only [B]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc1.le]
    _ = ENNReal.ofReal (8 * s0) * volume (Ico (0:ℝ) 1) +
          ENNReal.ofReal c1 * ∫⁻ t in Ico (0:ℝ) 1, ENNReal.ofReal (rayWeight K1 H θ t) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (8 * s0) * 1 + ENNReal.ofReal c1 *
          (ENNReal.ofReal s0 + ENNReal.ofReal (L1 / 4)) := by
        rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
        gcongr
    _ = ENNReal.ofReal (8 * s0 + c1 * (s0 + L1 / 4)) := by
        rw [mul_one, ← ENNReal.ofReal_add hs0 (by positivity), ← ENNReal.ofReal_mul hc1.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end Final

end Erdos514.ShortAscent
