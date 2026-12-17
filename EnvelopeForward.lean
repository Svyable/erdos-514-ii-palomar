module

public import Solution

/-!
# Universal power-lower-bounded length envelopes
The disk maximum and escape-to-maximum lemmas adapt
Erdos514/PathLength.lean to the registered statement's definitions.
The final corollary composes the adapter with the registered proof.
This file does not address the converse.
-/

@[expose] public section

open Filter Set MeasureTheory Polynomial
open scoped ENNReal Topology
attribute [local instance] Polynomial.algebraPi
namespace Erdos514.LengthPublication

/-- The maximum modulus controls the entire closed disk. -/
theorem norm_le_circleMaximum_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ CircleMaximum f r := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  have hne : U.Nonempty := Metric.nonempty_ball.mpr hr
  have hd : DiffContOnCl ℂ f U := hf.diffContOnCl
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
  have hwr : ‖w‖ = r := by
    simpa [U, frontier_ball (0 : ℂ) hr.ne', Metric.mem_sphere, dist_zero_right] using hw
  have hzcl : z ∈ closure U := by
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hbound : BddAbove (Set.range (fun v : {v : ℂ // ‖v‖ = r} => ‖f v‖)) := by
    refine ⟨‖f w‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    apply hmax
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simp [Metric.mem_closedBall, dist_zero_right, v.property]
  exact (hmax hzcl).trans (le_ciSup hbound ⟨w, hwr⟩)

/-- A path along which the modulus diverges forces the circle maximum
to diverge as well, by the disk maximum-modulus bound. -/
theorem circleMaximum_tendsto_of_escape {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hg : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) :
    Tendsto (CircleMaximum f) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨t, ht⟩ := (hg.eventually_ge_atTop b).exists
  filter_upwards [eventually_ge_atTop (max 1 ‖γ t‖)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  exact ht.trans (norm_le_circleMaximum_disk hf hr0 ((le_max_right _ _).trans hr))

def PowerLowerBound (H : ℝ → ℝ) : Prop :=
  ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x

def UniversalLittleO (H : ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ Escape γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        TotalDiskLength γ r ≤ ENNReal.ofReal (δ * H (CircleMaximum f r))

theorem universalLittleO_of_power (h : LengthStatement) (H : ℝ → ℝ)
    (hH : PowerLowerBound H) : UniversalLittleO H := by
  obtain ⟨c, α, hc, hα, henv⟩ := hH
  intro f hf ht
  obtain ⟨γ, hspeed, hescape, hg, hbound⟩ := h f hf ht
  have hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero, div_one] using hg 0
  refine ⟨γ, hspeed, hescape, hg, fun δ hδ => ?_⟩
  filter_upwards [hbound α hα (δ*c) (mul_pos hδ hc),
    (circleMaximum_tendsto_of_escape hf hval).eventually henv] with r hr hm
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hδ.le

theorem universalLittleO_of_power_unconditional (H : ℝ → ℝ)
    (hH : PowerLowerBound H) : UniversalLittleO H :=
  universalLittleO_of_power length_variant H hH

#print axioms universalLittleO_of_power
#print axioms universalLittleO_of_power_unconditional
end Erdos514.LengthPublication
