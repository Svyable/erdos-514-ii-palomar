module

public import Mathlib
public import Erdos514.HallCanonical

/-! Exact finite logarithmic deficit decomposition and center budget.
This is the analytic input to the Hall exceptional-set estimate, using
the already verified canonical factorization. Boundary harmonic data
are nonnegative and all zero weights are positive. No custom Blaschke
product, Riesz decomposition or global logarithm branch is needed. -/

@[expose] public section

open Complex Set Metric Filter MeromorphicOn Function
open scoped Topology

namespace Erdos514.HallCanonical

noncomputable def deficit (B : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log B - Real.log ‖g z‖

/-- The remainder's logarithmic deficit is harmonic throughout the
closed disk, from the canonical factor's analytic and zero-free fields. -/
theorem harmonic_deficit {g h : ℂ → ℂ} (D : ECanonicalDecomp g h 1) (B : ℝ) :
    InnerProductSpace.HarmonicOnNhd (deficit B h) (closedBall 0 1) := by
  intro z hz
  exact (InnerProductSpace.harmonicAt_const (Real.log B)).sub
    ((D.analyticOnNhd z hz).harmonicAt_log_norm (D.ne_zero z hz))

/-- The boundary data have nonnegative logarithmic deficit. -/
theorem boundary_deficit_nonneg {g h : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ B)
    (D : ECanonicalDecomp g h 1) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    0 ≤ deficit B h z := by
  unfold deficit
  rw [log_norm_boundary_eq hg hb D hz]
  exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (hb z hz)) (hbound z hz))

/-- The harmonic part is represented by its actual nonnegative
boundary values; its value at the center is the total mean mass. -/
theorem deficit_poisson {g h : ℂ → ℂ} (D : ECanonicalDecomp g h 1)
    (B : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.circleAverage (poissonKernel 0 z • deficit B h) 0 1 = deficit B h z :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (harmonic_deficit D B) hz

theorem deficit_center_average {g h : ℂ → ℂ} (D : ECanonicalDecomp g h 1) (B : ℝ) :
    Real.circleAverage (deficit B h) 0 1 = deficit B h 0 := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  simpa only [abs_one] using harmonic_deficit D B

theorem deficit_center_nonneg {g h : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ B)
    (D : ECanonicalDecomp g h 1) :
    0 ≤ deficit B h 0 := by
  rw [← deficit_center_average D B]
  apply Real.circleAverage_nonneg_of_nonneg
  intro z hz
  exact boundary_deficit_nonneg hg hb hbound D (by simpa only [abs_one] using hz)

/-- Unit-radius canonical factors are precisely the Green factors. -/
theorem canonicalFactor_one_apply (a z : ℂ) :
    canonicalFactor 1 a z = (1 - (starRingEnd ℂ) a * z)/(z-a) := by
  rw [canonicalFactor_apply]
  simp

theorem canonicalFactor_center_log (a : ℂ) :
    Real.log ‖canonicalFactor 1 a 0‖ = Real.log (1/‖a‖) := by
  rw [canonicalFactor_one_apply, norm_div]
  simp

/-- At a nonzero analytic point, the divisor is zero. -/
theorem interior_divisor_zero_at_nonzero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hne : g z ≠ 0) :
    divisor g (ball (0 : ℂ) 1) z = 0 := by
  have hm : MeromorphicOn g (ball (0 : ℂ) 1) :=
    fun w hw => hg.meromorphicOn w (ball_subset_closedBall hw)
  rw [hm.divisor_apply hz,
    order_zero_of_analytic_ne_zero (hg z (ball_subset_closedBall hz)) hne]
  simp

/-- A single finite divisor support works at all points. In particular
every support point is a genuine nonzero-radius interior zero. -/
theorem exists_finite_green_decomposition {g h : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h0 : g 0 ≠ 0) (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (D : ECanonicalDecomp g h 1) :
    ∃ s : Finset ℂ,
      (∀ a ∈ s, a ≠ 0 ∧ ‖a‖ < 1 ∧ g a = 0 ∧
        0 < divisor g (ball (0 : ℂ) 1) a) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0 →
        deficit B g z = deficit B h z +
          ∑ a ∈ s, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
            Real.log ‖canonicalFactor 1 a z‖) ∧
      deficit B g 0 = deficit B h 0 +
        ∑ a ∈ s, (divisor g (ball (0 : ℂ) 1) a : ℝ) * Real.log (1/‖a‖) := by
  classical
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
  refine ⟨s, hsupport, hdecomp, ?_⟩
  have he := hdecomp 0 (by simp) h0
  simpa only [canonicalFactor_center_log] using he

/-- The center deficit is the sum of the harmonic mass and the
nonnegative weighted zero costs. This gives the budget for the
singular envelopes and outer-zero atomic measure simultaneously. -/
theorem exists_hall_center_budget {g : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h0 : g 0 ≠ 0) (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ B) :
    ∃ h : ℂ → ℂ, ∃ s : Finset ℂ, ECanonicalDecomp g h 1 ∧
      (∀ a ∈ s, a ≠ 0 ∧ ‖a‖ < 1 ∧ g a = 0 ∧
        0 < divisor g (ball (0 : ℂ) 1) a) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0 →
        deficit B g z = deficit B h z +
          ∑ a ∈ s, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
            Real.log ‖canonicalFactor 1 a z‖) ∧
      0 ≤ deficit B h 0 ∧
      deficit B h 0 + (∑ a ∈ s, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
        Real.log (1/‖a‖)) = deficit B g 0 := by
  obtain ⟨h,D⟩ := exists_disk_canonical_factor hg h0
  obtain ⟨s, hs, hdec, hcenter⟩ := exists_finite_green_decomposition (B := B) hg h0 hb D
  exact ⟨h,s,D,hs,hdec,deficit_center_nonneg hg hb hbound D,hcenter.symm⟩

end Erdos514.HallCanonical
