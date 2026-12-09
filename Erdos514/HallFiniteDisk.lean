module

public import Erdos514.HallDeficit
public import Erdos514.HallZeroBudget
public import Erdos514.HallPeriodicLift
public import Erdos514.HallMaximal
public import Erdos514.HallTruncation
public import Erdos514.HallPoissonMaximal
public import Erdos514.HallBudget
public import Erdos514.HallGoodRadii

/-! Hall L11 on the closed unit disk: assembly of the canonical
decomposition (`HallDeficit`), zero envelopes and singular budget
(`HallZeroBudget`, PR #65), wrapped maximal transport (`HallPeriodicLift`,
PR #65) and the Vitali weak maximal bound (`HallMaximal`, PR #48/#64). -/

@[expose] public section

open Complex Set Metric Filter MeromorphicOn MeasureTheory
open scoped Topology ENNReal

namespace Erdos514.HallFiniteDisk
open Erdos514.HallCanonical Erdos514.HallGreenGeometry Erdos514.HallAngularMeasure
open Erdos514.HallZeroBudget Erdos514.HallConvolution

/-- Every interior zero has positive divisor value (the function is not
identically zero on the connected closed disk). -/
theorem divisor_pos_of_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) (h0 : g 0 ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzero : g z = 0) :
    0 < divisor g (ball (0 : ℂ) 1) z := by
  have hmer := hg.meromorphicOn
  have h0m : (0 : ℂ) ∈ closedBall 0 1 := by simp
  have hconn : IsConnected (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, h0m⟩
  have horder := order_zero_of_analytic_ne_zero (hg 0 h0m) h0
  have hfinite := (hmer.exists_meromorphicOrderAt_ne_top_iff_forall hconn).1
    ⟨⟨0, h0m⟩, by simp [horder]⟩
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hne : meromorphicOrderAt g z ≠ ⊤ := hfinite ⟨z, hzc⟩
  have hnz : meromorphicOrderAt g z ≠ 0 := by
    intro h
    exact (MeromorphicNFAt.meromorphicOrderAt_eq_zero_iff
      (hg z hzc).meromorphicNFAt).1 h hzero
  have hnn : 0 ≤ meromorphicOrderAt g z := (hg z hzc).meromorphicOrderAt_nonneg
  have hm : MeromorphicOn g (ball (0 : ℂ) 1) :=
    fun w hw => hg.meromorphicOn w (ball_subset_closedBall hw)
  rw [hm.divisor_apply hz]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hn] at hnz hnn ⊢
  simp only [WithTop.untop₀_coe]
  have : (0:ℤ) ≤ n := by exact_mod_cast hnn
  have : n ≠ 0 := by intro h; exact hnz (by simp [h])
  omega

/-- The center budget of `HallDeficit.exists_hall_center_budget`, with the
additional fact that the finite support contains every interior zero. -/
theorem exists_hall_budget_all_zeros {g : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h0 : g 0 ≠ 0) (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ B) :
    ∃ h : ℂ → ℂ, ∃ s : Finset ℂ, ECanonicalDecomp g h 1 ∧
      (∀ a ∈ s, a ≠ 0 ∧ ‖a‖ < 1 ∧ g a = 0 ∧
        0 < divisor g (ball (0 : ℂ) 1) a) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = 0 → z ∈ s) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0 →
        deficit B g z = deficit B h z +
          ∑ a ∈ s, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
            Real.log ‖canonicalFactor 1 a z‖) ∧
      0 ≤ deficit B h 0 ∧
      deficit B h 0 + (∑ a ∈ s, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
        Real.log (1/‖a‖)) = deficit B g 0 := by
  classical
  obtain ⟨h, D⟩ := exists_disk_canonical_factor hg h0
  let m := divisor g (ball (0 : ℂ) 1)
  have hf : m.support.Finite := D.meromorphicOn.divisor_ball_support_finite
  let s := hf.toFinset
  have hs (a : ℂ) : a ∈ s ↔ m a ≠ 0 := by
    simp [s, Function.mem_support]
  have hn : 0 ≤ m := (show AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) from
    fun z hz => hg z (ball_subset_closedBall hz)).divisor_nonneg
  have hsupport (a : ℂ) (ha : a ∈ s) :
      a ≠ 0 ∧ ‖a‖ < 1 ∧ g a = 0 ∧ 0 < m a := by
    have hma := (hs a).mp ha
    have hab : a ∈ ball (0 : ℂ) 1 := by
      by_contra hab
      exact hma (m.apply_eq_zero_of_notMem hab)
    have haz : g a = 0 := by
      by_contra hne
      exact hma (interior_divisor_zero_at_nonzero hg hab hne)
    have ha0 : a ≠ 0 := by
      intro he
      exact h0 (he ▸ haz)
    exact ⟨ha0, by simpa [mem_ball, dist_zero_right] using hab, haz,
      lt_of_le_of_ne (hn a) (Ne.symm hma)⟩
  have hzeros (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hzero : g z = 0) : z ∈ s :=
    (hs z).2 (ne_of_gt (divisor_pos_of_zero hg h0 hz hzero))
  have hdecomp (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hne : g z ≠ 0) :
      deficit B g z = deficit B h z +
        ∑ a ∈ s, (m a : ℝ) * Real.log ‖canonicalFactor 1 a z‖ := by
    have he := log_norm_canonical_factor hg hb D hz hne
    change Real.log ‖h z‖ =
      (∑ᶠ a : ℂ, (m a : ℝ) * Real.log ‖canonicalFactor 1 a z‖) + Real.log ‖g z‖ at he
    rw [finsum_eq_sum_of_support_subset (s := s) _ ?_] at he
    · unfold deficit
      linarith
    · intro a ha
      apply (hs a).2
      intro hzero
      exact ha (by simp [hzero])
  have hcenter := hdecomp 0 (by simp) h0
  simp only [canonicalFactor_center_log] at hcenter
  exact ⟨h, s, D, hsupport, hzeros, hdecomp,
    deficit_center_nonneg hg hb hbound D, hcenter.symm⟩

theorem circleMap_eq_polarPoint (φ : ℝ) : circleMap 0 1 φ = polarPoint 1 φ := by
  rw [polarPoint_eq_exp]
  simp [circleMap]

theorem circleAverage_eq_angular (f : ℂ → ℝ) :
    Real.circleAverage f 0 1 =
      (2*Real.pi)⁻¹ * ∫ φ, f (polarPoint 1 φ) ∂angularVolume := by
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity),
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  simp only [circleMap_eq_polarPoint, angularVolume]

theorem continuous_poissonKernel_polar {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun φ : ℝ => poissonKernel 0 z (polarPoint 1 φ)) := by
  have hp : Continuous (fun φ : ℝ => polarPoint 1 φ) := by
    simp only [polarPoint_eq_exp]
    fun_prop
  have hne : ∀ φ : ℝ, ‖(polarPoint 1 φ - 0) - (z - 0)‖ ^ 2 ≠ 0 := by
    intro φ
    have h1 := polarPoint_norm_of_nonneg (zero_le_one' ℝ) φ
    have h := norm_sub_norm_le (polarPoint 1 φ) z
    rw [h1] at h
    simp only [sub_zero]
    have : 0 < ‖polarPoint 1 φ - z‖ := by linarith
    positivity
  simp only [poissonKernel_def]
  exact Continuous.div (by fun_prop) (by fun_prop) hne

theorem continuous_poisson_gap {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    Continuous (fun φ : ℝ => poisson x (angularGap θ φ)) := by
  unfold poisson
  have hg : Continuous (fun φ : ℝ => angularGap θ φ) := by
    unfold angularGap
    fun_prop
  exact Continuous.div continuous_const (by fun_prop) (fun φ => by positivity)

/-- The harmonic term of the deficit is dominated by a constant times
its center value plus the Poisson potential of its boundary-data
measure. -/
theorem harmonic_part_le {H : ℂ → ℝ}
    (hrep : ∀ z ∈ ball (0 : ℂ) 1,
      Real.circleAverage (poissonKernel 0 z • H) 0 1 = H z)
    (hcenter : Real.circleAverage H 0 1 = H 0)
    (hcont : Continuous (fun φ : ℝ => H (polarPoint 1 φ)))
    (hnn : ∀ φ : ℝ, 0 ≤ H (polarPoint 1 φ))
    {r θ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi) :
    ENNReal.ofReal (H (polarPoint r θ)) ≤ ENNReal.ofReal (2 * H 0) +
      ENNReal.ofReal (4*Real.pi^2) * ∫⁻ φ, ENNReal.ofReal (poisson (1-r) (angularGap θ φ))
        ∂(angularVolume.withDensity
          (fun φ => ENNReal.ofReal (H (polarPoint 1 φ) / (2*Real.pi)))) := by
  set Hb : ℝ → ℝ := fun φ => H (polarPoint 1 φ) with hHb
  set z := polarPoint r θ with hzdef
  have hzn : ‖z‖ = r := polarPoint_norm_of_nonneg hr θ
  have hz : z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right, hzn] using hr1
  have hx : 0 < 1 - r := by linarith
  set p : ℝ → ℝ := fun φ => poisson (1-r) (angularGap θ φ) with hpdef
  have hpc : Continuous p := continuous_poisson_gap hx θ
  have hPc := continuous_poissonKernel_polar (z := z) (by rw [hzn]; exact hr1)
  have hpnn : ∀ φ, 0 ≤ p φ := fun φ => by
    simp only [hpdef, poisson]; positivity
  have hpi : 0 < 2*Real.pi := by positivity
  have hint (f : ℝ → ℝ) (hf : Continuous f) : Integrable f angularVolume :=
    hf.integrableOn_Icc
  have hzrep : H z = (2*Real.pi)⁻¹ *
      ∫ φ, poissonKernel 0 z (polarPoint 1 φ) * Hb φ ∂angularVolume := by
    rw [← hrep z hz, circleAverage_eq_angular]
    rfl
  have h0rep : H 0 = (2*Real.pi)⁻¹ * ∫ φ, Hb φ ∂angularVolume := by
    rw [← hcenter, circleAverage_eq_angular]
  have hmono : (∫ φ, poissonKernel 0 z (polarPoint 1 φ) * Hb φ ∂angularVolume) ≤
      ∫ φ, (2 + 4*Real.pi^2 * p φ) * Hb φ ∂angularVolume := by
    apply setIntegral_mono_on (hint _ (hPc.mul hcont)) (hint _ ((by fun_prop : Continuous
      (fun φ => 2 + 4*Real.pi^2 * p φ)).mul hcont)) measurableSet_Icc
    intro φ hφ
    exact mul_le_mul_of_nonneg_right (polar_poisson_bound hr hr1 hθ0 hθ hφ.1 hφ.2) (hnn φ)
  have hsplit : (∫ φ, (2 + 4*Real.pi^2 * p φ) * Hb φ ∂angularVolume) =
      2 * (∫ φ, Hb φ ∂angularVolume) +
        4*Real.pi^2 * ∫ φ, p φ * Hb φ ∂angularVolume := by
    have e : (fun φ => (2 + 4*Real.pi^2 * p φ) * Hb φ) =
        fun φ => 2 * Hb φ + 4*Real.pi^2 * (p φ * Hb φ) := by
      funext φ; ring
    rw [e, integral_add (f := fun φ => 2 * Hb φ) (g := fun φ => 4*Real.pi^2 * (p φ * Hb φ))
      ((hint _ hcont).const_mul 2) ((hint _ (hpc.mul hcont)).const_mul _),
      integral_const_mul, integral_const_mul]
  set X := (2*Real.pi)⁻¹ * ∫ φ, p φ * Hb φ ∂angularVolume with hX
  have hXnn : 0 ≤ X := mul_nonneg (by positivity)
    (integral_nonneg (fun φ => mul_nonneg (hpnn φ) (hnn φ)))
  have hreal : H z ≤ 2 * H 0 + 4*Real.pi^2 * X := by
    rw [hzrep, h0rep, hX]
    have := mul_le_mul_of_nonneg_left (hmono.trans_eq hsplit)
      (inv_nonneg.mpr hpi.le)
    linarith [this]
  have hXl : ENNReal.ofReal X = ∫⁻ φ, ENNReal.ofReal (p φ)
      ∂(angularVolume.withDensity (fun φ => ENNReal.ofReal (Hb φ / (2*Real.pi)))) := by
    have hmd : Measurable (fun φ => ENNReal.ofReal (Hb φ / (2*Real.pi))) :=
      ENNReal.measurable_ofReal.comp ((hcont.div_const _).measurable)
    have hmp : Measurable (fun φ => ENNReal.ofReal (p φ)) :=
      ENNReal.measurable_ofReal.comp hpc.measurable
    rw [lintegral_withDensity_eq_lintegral_mul (g := fun φ => ENNReal.ofReal (p φ)) _ hmd hmp]
    have e : X = ∫ φ, Hb φ / (2*Real.pi) * p φ ∂angularVolume := by
      rw [hX, ← integral_const_mul]
      congr 1; funext φ; field_simp
    rw [e, ofReal_integral_eq_lintegral_ofReal (f := fun φ => Hb φ / (2*Real.pi) * p φ)
      (hint _ ((hcont.div_const _).mul hpc))
      (Eventually.of_forall (fun φ => mul_nonneg (div_nonneg (hnn φ) hpi.le) (hpnn φ)))]
    congr 1; funext φ
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (div_nonneg (hnn φ) hpi.le)]
  calc
    ENNReal.ofReal (H z) ≤ ENNReal.ofReal (2 * H 0 + 4*Real.pi^2 * X) :=
      ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (2 * H 0) + ENNReal.ofReal (4*Real.pi^2 * X) := ENNReal.ofReal_add_le
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := 4*Real.pi^2) (q := X) (by positivity), hXl]

/-- A radial point hitting a nonzero complex number determines its
direction: the wrapped gap to its phase vanishes. -/
theorem gap_zero_of_polar_eq {r θ : ℝ} {a : ℂ} (hr : 0 ≤ r) (ha : a ≠ 0)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi) (h : polarPoint r θ = a) :
    angularGap θ (phase a) = 0 := by
  have hn : ‖a‖ = r := by rw [← h, polarPoint_norm_of_nonneg hr]
  have hr0 : r ≠ 0 := by
    intro h0; apply ha; rw [← norm_eq_zero, hn, h0]
  have hpa := polarPoint_phase a
  rw [hn] at hpa
  have he : Complex.exp ((θ:ℂ) * Complex.I) = Complex.exp ((phase a : ℂ) * Complex.I) := by
    have h2 : polarPoint r θ = polarPoint r (phase a) := h.trans hpa.symm
    rw [polarPoint_eq_exp, polarPoint_eq_exp] at h2
    exact mul_left_cancel₀ (by exact_mod_cast hr0) h2
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hθφ : θ = phase a + n * (2*Real.pi) := by
    have := congrArg Complex.im hn'
    simp at this
    linarith
  have hb := phase_bounds a
  rw [Erdos514.HallPoissonMaximal.angularGap_eq_dist hθ0 hθ hb.1 hb.2, hθφ]
  have : ((phase a + n * (2*Real.pi) : ℝ) : AddCircle (2*Real.pi)) =
      ((phase a : ℝ) : AddCircle (2*Real.pi)) := by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  rw [this, dist_self]

theorem one_sub_le_log_inv {q : ℝ} (hq : 0 < q) : 1 - q ≤ Real.log (1/q) := by
  rw [one_div, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hq]

/-- The finite-disk Hall constant `C_H = 4 C_J + 3840 π²`. -/
noncomputable def hallConstant : ℝ := 4 * budgetConstant + 3840 * Real.pi^2

theorem hallConstant_ge : 128 * Real.pi ≤ hallConstant := by
  unfold hallConstant
  have := budgetConstant_nonneg
  have hp := Real.pi_gt_three
  nlinarith [Real.pi_pos]

theorem ofReal_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ S, f i) ≤ ∑ i ∈ S, ENNReal.ofReal (f i) :=
  S.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) f

/-- Weight of the atomic (outer-zero) part of the boundary measure. -/
noncomputable def outerWeight (m : ℂ → ℝ) (a : ℂ) : ℝ :=
  if ‖a‖ ≤ 1/2 then 0 else m a * (1 - ‖a‖)

/-- Regular part of one zero, split into a constant and a Poisson atom. -/
theorem regular_weighted_le {m q φ r θ : ℝ} (hm : 0 ≤ m) (hq1 : q < 1) (hr1 : r < 1) :
    ENNReal.ofReal m * regular q φ r θ ≤
      ENNReal.ofReal (16 * (if q ≤ 1/2 then 0 else m * (1 - q))) +
        ENNReal.ofReal (4*Real.pi^2) *
          (ENNReal.ofReal (if q ≤ 1/2 then 0 else m * (1 - q)) *
            ENNReal.ofReal (poisson (1-r) (angularGap θ φ))) := by
  unfold regular
  split_ifs with h
  · simp
  · have hy : 0 ≤ 1 - q := by linarith
    have hx : 0 < 1 - r := by linarith
    have hp : 0 ≤ poisson (1-r) (angularGap θ φ) := by
      unfold poisson
      positivity
    rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    calc
      _ = ENNReal.ofReal (16 * (m * (1 - q)) +
          4*Real.pi^2 * (m * (1 - q) * poisson (1-r) (angularGap θ φ))) := by
        congr 1; ring
      _ ≤ _ := ENNReal.ofReal_add_le

/-- **Finite-disk Hall estimate (L11).** Let `g` be analytic on a
neighbourhood of the closed unit disk, nonzero at `0` and on the unit
circle, with `‖g‖ ≤ B` on the circle. For every `L > 0` the set of
directions in one period along which `‖g‖ < B e^{-L}` at some radius
in `[0,1)` has angular measure at most `C_H · log(B/‖g 0‖) / L`, with
the absolute constant `C_H = hallConstant`. -/
theorem finite_disk_hall {g : ℂ → ℂ} {B L : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) (h0 : g 0 ≠ 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ B) (hL : 0 < L) :
    angularVolume {θ : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        ‖g (polarPoint r θ)‖ < B * Real.exp (-L)} ≤
      ENNReal.ofReal (hallConstant * deficit B g 0 / L) := by
  classical
  obtain ⟨h, s, D, hsupp, hzeros, hdec, hH0, hcenter⟩ :=
    exists_hall_budget_all_zeros hg h0 hb hbound
  set M := deficit B g 0 with hMdef
  set Bad := {θ : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        ‖g (polarPoint r θ)‖ < B * Real.exp (-L)} with hBad
  let m : ℂ → ℝ := fun a => (divisor g (ball (0 : ℂ) 1) a : ℝ)
  have hm0 : ∀ a ∈ s, 0 ≤ m a := fun a ha => by
    have := (hsupp a ha).2.2.2
    simp only [m]; exact_mod_cast this.le
  have hq : ∀ a ∈ s, 0 < ‖a‖ ∧ ‖a‖ < 1 := fun a ha =>
    ⟨norm_pos_iff.mpr (hsupp a ha).1, (hsupp a ha).2.1⟩
  have hcost : ∀ a ∈ s, 0 ≤ Real.log (1/‖a‖) := fun a ha =>
    Real.log_nonneg ((le_div_iff₀ (hq a ha).1).2 (by linarith [(hq a ha).2]))
  set Z := ∑ a ∈ s, m a * Real.log (1/‖a‖) with hZ
  have hZnn : 0 ≤ Z := Finset.sum_nonneg (fun a ha => mul_nonneg (hm0 a ha) (hcost a ha))
  have hMZ : deficit B h 0 + Z = M := hcenter
  have hM0 : 0 ≤ M := by linarith
  have hB : 0 < B := by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    exact (norm_pos_iff.mpr (hb 1 h1)).trans_le (hbound 1 h1)
  have hvol_univ : angularVolume univ = ENNReal.ofReal (2*Real.pi) := by
    simp [angularVolume, Real.volume_Icc]
  by_cases hML : L/64 < M
  · calc
      angularVolume Bad ≤ angularVolume univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (2*Real.pi) := hvol_univ
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ hL]
        have := hallConstant_ge
        nlinarith [Real.pi_pos]
  push_neg at hML
  -- boundary data
  set Hd := deficit B h with hHd
  have hnn : ∀ φ : ℝ, 0 ≤ Hd (polarPoint 1 φ) := fun φ =>
    boundary_deficit_nonneg hg hb hbound D (by
      simp [mem_sphere, dist_zero_right, polarPoint_norm_of_nonneg zero_le_one])
  have hcont : Continuous (fun φ : ℝ => Hd (polarPoint 1 φ)) := by
    have hp : Continuous (fun φ : ℝ => polarPoint 1 φ) := by
      simp only [polarPoint_eq_exp]; fun_prop
    have hmem : ∀ φ : ℝ, polarPoint 1 φ ∈ closedBall (0 : ℂ) 1 := fun φ => by
      simp [polarPoint_norm_of_nonneg zero_le_one]
    have hhc : Continuous (fun φ : ℝ => h (polarPoint 1 φ)) :=
      (D.analyticOnNhd.continuousOn).comp_continuous hp hmem
    have hne : ∀ φ : ℝ, ‖h (polarPoint 1 φ)‖ ≠ 0 := fun φ =>
      norm_ne_zero_iff.mpr (D.ne_zero _ (hmem φ))
    simp only [hHd, deficit]
    exact continuous_const.sub (hhc.norm.log hne)
  set w : ℂ → ℝ := outerWeight m with hw
  have hw0 : ∀ a ∈ s, 0 ≤ w a := fun a ha => by
    simp only [hw, outerWeight]; split_ifs
    · rfl
    · exact mul_nonneg (hm0 a ha) (by linarith [(hq a ha).2])
  have hwle : ∀ a ∈ s, w a ≤ m a * Real.log (1/‖a‖) := fun a ha => by
    simp only [hw, outerWeight]; split_ifs
    · exact mul_nonneg (hm0 a ha) (hcost a ha)
    · exact mul_le_mul_of_nonneg_left (one_sub_le_log_inv (hq a ha).1) (hm0 a ha)
  set W := ∑ a ∈ s, w a with hW
  have hWZ : W ≤ Z := Finset.sum_le_sum hwle
  have hWnn : 0 ≤ W := Finset.sum_nonneg hw0
  let dens : ℝ → ℝ≥0∞ := fun φ => ENNReal.ofReal (Hd (polarPoint 1 φ) / (2*Real.pi))
  have hdens : Measurable dens :=
    ENNReal.measurable_ofReal.comp ((hcont.div_const _).measurable)
  let νH : Measure ℝ := angularVolume.withDensity dens
  let νZ : Measure ℝ := ∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac (phase a)
  let ν : Measure ℝ := νH + νZ
  have hνH : νH univ = ENNReal.ofReal (Hd 0) := by
    simp only [νH, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hc := deficit_center_average D B
    rw [circleAverage_eq_angular] at hc
    have hc' : Hd 0 = (2*Real.pi)⁻¹ * ∫ φ, Hd (polarPoint 1 φ) ∂angularVolume := hc.symm
    have hI : Integrable (fun φ => Hd (polarPoint 1 φ) / (2*Real.pi)) angularVolume :=
      (hcont.div_const _).integrableOn_Icc
    have := ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall (fun φ => div_nonneg (hnn φ) (by positivity)))
    simp only [dens]
    rw [hc', ← this, integral_div]
    congr 1; field_simp
  have hνZ : νZ univ = ENNReal.ofReal W := by
    simp only [νZ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [hW, ENNReal.ofReal_sum_of_nonneg hw0]
  have hν : ν univ ≤ ENNReal.ofReal M := by
    simp only [ν, Measure.add_apply, hνH, hνZ]
    rw [← ENNReal.ofReal_add (by simpa [hHd] using hH0) hWnn]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let J : ℝ → ℝ≥0∞ := fun θ => ∑ a ∈ s, ENNReal.ofReal (m a) * singular ‖a‖ (phase a) θ
  have hJm : Measurable J :=
    Finset.measurable_sum _ (fun a _ => (measurable_singular _ _).const_mul _)
  have hbudget : (∫⁻ θ, J θ ∂angularVolume) ≤ ENNReal.ofReal (budgetConstant * M) := by
    refine (finite_singular_budget s (fun a => ‖a‖) phase m (fun a ha => hq a ha)
      (fun a _ => phase_bounds a) hm0).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) budgetConstant_nonneg
  let N : Set ℝ := ⋃ a ∈ s, {θ | angularGap θ (phase a) = 0}
  have hN : angularVolume N = 0 :=
    (measure_biUnion_null_iff s.countable_toSet).2 (fun a _ => zero_gap_null _)
  have hgz : ∀ θ ∈ Icc 0 (2*Real.pi), θ ∉ N → ∀ r : ℝ, 0 ≤ r → r < 1 →
      g (polarPoint r θ) ≠ 0 := by
    intro θ hθ hθN r hr hr1 hzero
    have hzb : polarPoint r θ ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, polarPoint_norm_of_nonneg hr] using hr1
    have hs' := hzeros _ hzb hzero
    apply hθN
    exact mem_biUnion hs' (gap_zero_of_polar_eq hr (hsupp _ hs').1 hθ.1 hθ.2 rfl)
  set lam : ℝ := L / (128 * Real.pi^2) with hlamdef
  have hlam : 0 < lam := by positivity
  have hweak : ∀ (η : Measure ℝ) (R : ℝ),
      volume {θ : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
        ENNReal.ofReal (lam*s) ≤ η (ball θ s)} ≤
        ENNReal.ofReal (10/lam)*η Set.univ :=
    fun η R => Erdos514.HallMaximal.real_weak_maximal_bound η R lam hlam
  let Dfun : ℝ → ℝ → ℝ≥0∞ := fun x θ =>
    if x ≤ 1 then ENNReal.ofReal (deficit B g (polarPoint (1-x) θ)) else 0
  have hFgap : ∀ θ ∈ Icc 0 (2*Real.pi), ∀ φ ∈ Icc 0 (2*Real.pi), ∀ x : ℝ,
      poisson x (dist (angularGap φ θ) (0:ℝ)) = poisson x (angularGap θ φ) := by
    intro θ hθ φ hφ x
    rw [Real.dist_eq, sub_zero, angularGap_symm,
      abs_of_nonneg (angularGap_bounds hθ.1 hθ.2 hφ.1 hφ.2).1]
  have hwin : ∀ θ ∈ Icc 0 (2*Real.pi), ∀ x : ℝ,
      (∫⁻ φ, ENNReal.ofReal (poisson x (dist (angularGap φ θ) (0:ℝ)))
        ∂Erdos514.HallPeriodicLift.window ν) =
      (∫⁻ φ, ENNReal.ofReal (poisson x (angularGap θ φ)) ∂νH) +
        ∑ a ∈ s, ENNReal.ofReal (w a) *
          ENNReal.ofReal (poisson x (angularGap θ (phase a))) := by
    intro θ hθ x
    have hFm : Measurable (fun φ : ℝ =>
        ENNReal.ofReal (poisson x (dist (angularGap φ θ) (0:ℝ)))) := by
      unfold poisson angularGap; fun_prop
    simp only [Erdos514.HallPeriodicLift.window, ν, Measure.restrict_add,
      lintegral_add_measure]
    congr 1
    · have hae : ∀ᵐ φ ∂νH, φ ∈ Icc 0 (2*Real.pi) :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
      rw [Measure.restrict_eq_self_of_ae_mem hae]
      refine lintegral_congr_ae (hae.mono (fun φ hφ => ?_))
      simp only [hFgap θ hθ φ hφ x]
    · rw [← lintegral_indicator measurableSet_Icc]
      simp only [νZ, lintegral_finsetSum_measure, lintegral_smul_measure]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [lintegral_dirac' _ (hFm.indicator measurableSet_Icc),
        indicator_of_mem (phase_bounds a), smul_eq_mul, hFgap θ hθ _ (phase_bounds a) x]
  set C : ℝ≥0∞ := ENNReal.ofReal (4*Real.pi^2) with hC
  set base : ℝ≥0∞ := ENNReal.ofReal (2 * Hd 0) + ENNReal.ofReal (16 * W) with hbase
  have hmajor : ∀ θ ∈ Icc 0 (2*Real.pi), θ ∉ N → ∀ x : ℝ, 0 < x →
      Dfun x θ ≤ base + J θ + C *
        (∫⁻ φ, ENNReal.ofReal (poisson x (dist (angularGap φ θ) (0:ℝ)))
          ∂Erdos514.HallPeriodicLift.window ν) := by
    intro θ hθ hθN x hx
    by_cases hx1 : x ≤ 1
    swap
    · simp only [Dfun, if_neg hx1]; exact bot_le
    simp only [Dfun, if_pos hx1]
    set r := 1 - x with hrdef
    have hr : 0 ≤ r := by linarith
    have hr1 : r < 1 := by linarith
    have hxr : x = 1 - r := by linarith
    set z := polarPoint r θ with hzdef
    have hzc : z ∈ closedBall (0 : ℂ) 1 := by
      simp [hzdef, polarPoint_norm_of_nonneg hr]; linarith
    have hdz := hdec z hzc (hgz θ hθ hθN r hr hr1)
    rw [hwin θ hθ x, hdz, hxr]
    -- harmonic part
    have hH := harmonic_part_le (H := Hd) (fun z hz => deficit_poisson D B hz)
      (deficit_center_average D B) hcont hnn hr hr1 hθ.1 hθ.2
    -- zero part
    have hgap : ∀ a ∈ s, 0 < angularGap θ (phase a) := fun a ha => by
      have h1 := (angularGap_bounds hθ.1 hθ.2 (phase_bounds a).1 (phase_bounds a).2).1
      refine lt_of_le_of_ne h1 (fun h2 => hθN (mem_biUnion ha h2.symm))
    have hterm : ∀ a ∈ s, ENNReal.ofReal (m a * Real.log ‖canonicalFactor 1 a z‖) ≤
        ENNReal.ofReal (m a) * singular ‖a‖ (phase a) θ +
          (ENNReal.ofReal (16 * w a) + C * (ENNReal.ofReal (w a) *
            ENNReal.ofReal (poisson (1-r) (angularGap θ (phase a))))) := by
      intro a ha
      have he := canonical_le_envelopes (hq a ha).1 (hq a ha).2 hr hr1
        (phase_bounds a).1 (phase_bounds a).2 hθ.1 hθ.2 (hgap a ha)
      rw [polarPoint_phase a] at he
      have hreg := regular_weighted_le (m := m a) (φ := phase a) (θ := θ)
        (hm0 a ha) (hq a ha).2 hr1
      rw [ENNReal.ofReal_mul (hm0 a ha)]
      calc
        _ ≤ ENNReal.ofReal (m a) * (singular ‖a‖ (phase a) θ + regular ‖a‖ (phase a) r θ) :=
          by gcongr
        _ = ENNReal.ofReal (m a) * singular ‖a‖ (phase a) θ +
            ENNReal.ofReal (m a) * regular ‖a‖ (phase a) r θ := mul_add _ _ _
        _ ≤ _ := add_le_add le_rfl hreg
    have hsum : ENNReal.ofReal (∑ a ∈ s, m a * Real.log ‖canonicalFactor 1 a z‖) ≤
        J θ + (ENNReal.ofReal (16 * W) + C * ∑ a ∈ s, ENNReal.ofReal (w a) *
            ENNReal.ofReal (poisson (1-r) (angularGap θ (phase a)))) := by
      have h16 : ∑ a ∈ s, ENNReal.ofReal (16 * w a) = ENNReal.ofReal (16 * W) := by
        rw [hW, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun a ha => by
          have := hw0 a ha; positivity)]
      refine (ofReal_finset_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h16, ← Finset.mul_sum]
    calc
      ENNReal.ofReal (Hd z + ∑ a ∈ s, m a * Real.log ‖canonicalFactor 1 a z‖) ≤
          ENNReal.ofReal (Hd z) +
            ENNReal.ofReal (∑ a ∈ s, m a * Real.log ‖canonicalFactor 1 a z‖) :=
        ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal (2 * Hd 0) + C * ∫⁻ φ, ENNReal.ofReal (poisson (1-r)
            (angularGap θ φ)) ∂νH) +
          (J θ + (ENNReal.ofReal (16 * W) + C * ∑ a ∈ s, ENNReal.ofReal (w a) *
            ENNReal.ofReal (poisson (1-r) (angularGap θ (phase a))))) :=
        add_le_add hH hsum
      _ = _ := by ring
  have hH0' : 0 ≤ Hd 0 := hH0
  have hthreshold : base + ENNReal.ofReal (L/4) + C * ENNReal.ofReal (8*lam) ≤
      ENNReal.ofReal L := by
    simp only [hbase, hC]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h8 : 4*Real.pi^2*(8*lam) = L/4 := by
      rw [hlamdef]; field_simp; ring
    rw [h8]
    nlinarith
  have hmain := Erdos514.HallPeriodicLift.wrapped_radial_bad_measure_le ν J Dfun N
    hM0 hν hlam hweak (base := base) (C := C) (j := ENNReal.ofReal (L/4))
    (L := ENNReal.ofReal L) (B := ENNReal.ofReal (budgetConstant * M))
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top
    hJm.aemeasurable hbudget hN hmajor hthreshold
  have hsub : Bad ∩ Icc 0 (2*Real.pi) ⊆
      {θ | θ ∈ Icc 0 (2*Real.pi) ∧ ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal L < Dfun x θ} ∪ N := by
    rintro θ ⟨⟨r, hr, hr1, hlt⟩, hθ⟩
    by_cases hθN : θ ∈ N
    · exact Or.inr hθN
    left
    refine ⟨hθ, 1 - r, by linarith, ?_⟩
    have hgz' := hgz θ hθ hθN r hr hr1
    have hpos : 0 < ‖g (polarPoint r θ)‖ := norm_pos_iff.mpr hgz'
    have hl := Erdos514.HallBudget.log_gt_of_modulus_lt hB hpos hlt
    simp only [Dfun, if_pos (by linarith : 1 - r ≤ 1), sub_sub_cancel]
    rw [ENNReal.ofReal_lt_ofReal_iff (hL.trans (by
      rw [deficit, ← Real.log_div hB.ne' hpos.ne']; exact hl))]
    rw [deficit, ← Real.log_div hB.ne' hpos.ne']
    exact hl
  have hcompl : angularVolume (Icc 0 (2*Real.pi))ᶜ = 0 := by
    simp [angularVolume, Measure.restrict_apply measurableSet_Icc.compl]
  calc
    angularVolume Bad ≤ angularVolume ((Bad ∩ Icc 0 (2*Real.pi)) ∪ (Icc 0 (2*Real.pi))ᶜ) := by
      apply measure_mono
      intro θ hθ
      by_cases h : θ ∈ Icc 0 (2*Real.pi)
      · exact Or.inl ⟨hθ, h⟩
      · exact Or.inr h
    _ ≤ angularVolume (Bad ∩ Icc 0 (2*Real.pi)) + angularVolume (Icc 0 (2*Real.pi))ᶜ :=
      measure_union_le _ _
    _ = angularVolume (Bad ∩ Icc 0 (2*Real.pi)) := by rw [hcompl, add_zero]
    _ ≤ angularVolume ({θ | θ ∈ Icc 0 (2*Real.pi) ∧ ∃ x : ℝ, 0 < x ∧
          ENNReal.ofReal L < Dfun x θ} ∪ N) := measure_mono hsub
    _ ≤ angularVolume {θ | θ ∈ Icc 0 (2*Real.pi) ∧ ∃ x : ℝ, 0 < x ∧
          ENNReal.ofReal L < Dfun x θ} + angularVolume N := measure_union_le _ _
    _ = angularVolume {θ | θ ∈ Icc 0 (2*Real.pi) ∧ ∃ x : ℝ, 0 < x ∧
          ENNReal.ofReal L < Dfun x θ} := by rw [hN, add_zero]
    _ ≤ ENNReal.ofReal (budgetConstant * M) / ENNReal.ofReal (L/4) +
          ENNReal.ofReal (30*M/lam) := hmain
    _ = ENNReal.ofReal (hallConstant * M / L) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_add (div_nonneg (mul_nonneg budgetConstant_nonneg hM0) (by positivity))
          (by positivity)]
      congr 1
      rw [hlamdef, hallConstant]
      field_simp
      ring

/-- **Hall estimate on the open unit disk (L12).** For `g` holomorphic
on the open unit disk with `‖g‖ ≤ B` there and `g 0 ≠ 0`, the
directions along which `‖g‖ < B e^{-L}` somewhere on the radius have
angular measure at most `C_H · log(B/‖g 0‖)/L`. No boundary-nonvanishing
hypothesis is needed: it is discharged at the good truncation radii of
PR #42 (`Hall123.exists_good_truncation_radii`). -/
theorem disk_hall {g : ℂ → ℂ} {B L : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (h0 : g 0 ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ B) (hL : 0 < L) :
    angularVolume (HallTruncation.badBelow (HallTruncation.radialModulus g)
        (B * Real.exp (-L)) 1) ≤
      ENNReal.ofReal (hallConstant * deficit B g 0 / L) := by
  obtain ⟨t, hmono, hIoo, hgood, hlim⟩ := Erdos514.Hall123.exists_good_truncation_radii hg h0
  apply HallTruncation.full_disk_bad_le angularVolume g _ hmono.monotone
    (fun n => ⟨(hIoo n).1, (hIoo n).2.le⟩) hlim
  intro n
  set τ := t n with hτ
  have hτ0 : 0 < τ := (hIoo n).1
  have hτ1 : τ < 1 := (hIoo n).2
  set gn : ℂ → ℂ := fun z => g (((τ : ℝ) : ℂ) * z) with hgn
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, ((τ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hτ0]
    nlinarith [norm_nonneg z]
  have hgan : AnalyticOnNhd ℂ gn (closedBall 0 1) := by
    intro z hz
    exact (hg _ (hin z hz)).comp (analyticAt_const.mul analyticAt_id)
  have h0n : gn 0 ≠ 0 := by simpa [hgn] using h0
  have hbn : ∀ z ∈ sphere (0 : ℂ) 1, gn z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have he : ((τ : ℝ) : ℂ) * z = Erdos514.Hall123.rayPoint τ z.arg := by
      unfold Erdos514.Hall123.rayPoint
      congr 1
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz1] at this
      simpa using this.symm
    simp only [hgn, he]
    exact hgood n z.arg
  have hbdn : ∀ z ∈ sphere (0 : ℂ) 1, ‖gn z‖ ≤ B := fun z hz =>
    hbound _ (hin z (sphere_subset_closedBall hz))
  have hdef : deficit B gn 0 = deficit B g 0 := by simp [deficit, hgn]
  have hset : HallTruncation.badBelow (HallTruncation.radialModulus gn) (B * Real.exp (-L)) 1 =
      {θ : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ‖gn (polarPoint r θ)‖ < B * Real.exp (-L)} := by
    ext θ
    simp only [HallTruncation.badBelow, HallTruncation.radialModulus, polarPoint_eq_exp,
      mem_setOf_eq]
  rw [hset, ← hdef]
  exact finite_disk_hall hgan h0n hbn hbdn hL

/-- **Good-ray selection (L13).** If an angular window `G` has more mass
than the Hall budget, some direction in `G` keeps `‖g‖ ≥ B e^{-L}` along
the whole radius `[0,1)`. -/
theorem exists_hall_good_ray {g : ℂ → ℂ} {B L : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (h0 : g 0 ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ B) (hL : 0 < L) (G : Set ℝ)
    (hG : ENNReal.ofReal (hallConstant * deficit B g 0 / L) < angularVolume G) :
    ∃ θ ∈ G, ∀ r : ℝ, 0 ≤ r → r < 1 →
      B * Real.exp (-L) ≤ ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
  HallTruncation.exists_good_ray angularVolume G _ _ (disk_hall hg h0 hbound hL) hG

end Erdos514.HallFiniteDisk
