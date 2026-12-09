module

public import Mathlib
public import Erdos514.Defs

/-!
# Adaptive comparison functions

The universal negative statement and the adaptive positive statement have
different quantifier orders. This elementary selection theorem uses only
local boundedness of the comparison input and divergence of the numerator.
It does not assume the existence of an escaping path for every entire function.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Erdos514.AdaptiveComparison

/-- A nonempty set of candidate upper bounds for a slow comparison.
The cap max 1 u prevents an empty infimum even if B is bounded. -/
noncomputable def comparisonSet (D B : ℝ → ℝ) (u : ℝ) : Set ℝ :=
  insert (max 1 u) {y | ∃ t : ℝ, 0 ≤ t ∧ u ≤ B t ∧ y = max 1 (D t)}

noncomputable def slowComparison (D B : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf (comparisonSet D B u)

theorem comparisonSet_nonempty (D B : ℝ → ℝ) (u : ℝ) :
    (comparisonSet D B u).Nonempty :=
  ⟨max 1 u, Set.mem_insert _ _⟩

theorem comparisonSet_one_le {D B : ℝ → ℝ} {u y : ℝ}
    (hy : y ∈ comparisonSet D B u) : 1 ≤ y := by
  rcases Set.mem_insert_iff.mp hy with heq | h
  · rw [heq]
    exact le_max_left _ _
  · obtain ⟨t, _, _, rfl⟩ := h
    exact le_max_left _ _

theorem comparisonSet_bddBelow (D B : ℝ → ℝ) (u : ℝ) :
    BddBelow (comparisonSet D B u) :=
  ⟨1, fun _ hy => comparisonSet_one_le hy⟩

theorem slowComparison_one_le (D B : ℝ → ℝ) (u : ℝ) :
    1 ≤ slowComparison D B u :=
  le_csInf (comparisonSet_nonempty D B u) (fun _ hy => comparisonSet_one_le hy)

theorem slowComparison_cap (D B : ℝ → ℝ) (u : ℝ) :
    slowComparison D B u ≤ max 1 u :=
  csInf_le (comparisonSet_bddBelow D B u) (Set.mem_insert _ _)

theorem slowComparison_le (D B : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    slowComparison D B (B t) ≤ max 1 (D t) := by
  apply csInf_le (comparisonSet_bddBelow D B (B t))
  exact Set.mem_insert_of_mem _ ⟨t, ht, le_rfl, rfl⟩

theorem slowComparison_mono (D B : ℝ → ℝ) : Monotone (slowComparison D B) := by
  intro u v huv
  apply le_csInf (comparisonSet_nonempty D B v)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with heq | h
  · rw [heq]
    exact (slowComparison_cap D B u).trans (max_le_max le_rfl huv)
  · obtain ⟨t, ht, hvt, heq⟩ := h
    rw [heq]
    apply csInf_le (comparisonSet_bddBelow D B u)
    exact Set.mem_insert_of_mem _ ⟨t, ht, huv.trans hvt, rfl⟩

/-- Local boundedness of B ensures that large inputs in the infimum
can only come from times at which D is uniformly large. -/
theorem slowComparison_tendsto (D B : ℝ → ℝ) (hD : Tendsto D atTop atTop)
    (hB : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, B t ≤ C) :
    Tendsto (slowComparison D B) atTop atTop := by
  apply tendsto_atTop.2
  intro L
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hD.eventually_ge_atTop L)
  obtain ⟨C, hC⟩ := hB T
  refine eventually_atTop.2 ⟨max L (C + 1), ?_⟩
  intro u hu
  apply le_csInf (comparisonSet_nonempty D B u)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with heq | h
  · rw [heq]
    exact ((le_max_left L (C + 1)).trans hu).trans (le_max_right _ _)
  · obtain ⟨t, ht, hut, heq⟩ := h
    have htT : T ≤ t := by
      by_contra h
      have hbt := hC t ⟨ht, (lt_of_not_ge h).le⟩
      have hcu := (le_max_right L (C + 1)).trans hu
      linarith
    rw [heq]
    exact (hT t htT).trans (le_max_right _ _)

/-- If A diverges and B is locally bounded above, there exists a positive,
nondecreasing divergent comparison for which A / Φ(B) diverges. -/
theorem exists_adaptive_comparison (A B : ℝ → ℝ) (hA : Tendsto A atTop atTop)
    (hB : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, B t ≤ C) :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ u : ℝ, 1 ≤ Φ u) ∧ Tendsto Φ atTop atTop ∧
      Tendsto (fun t => A t / Φ (B t)) atTop atTop := by
  let D : ℝ → ℝ := fun t => Real.sqrt (A t)
  let Φ : ℝ → ℝ := slowComparison D B
  have hD : Tendsto D atTop atTop := Real.tendsto_sqrt_atTop.comp hA
  refine ⟨Φ, slowComparison_mono D B, slowComparison_one_le D B,
    slowComparison_tendsto D B hD hB, ?_⟩
  apply tendsto_atTop.2
  intro L
  filter_upwards [eventually_ge_atTop (0 : ℝ), hA.eventually_ge_atTop 1,
    hD.eventually_ge_atTop L] with t ht hAt hDt
  have hDpos : 0 < D t := by
    dsimp [D]
    exact Real.sqrt_pos.2 (zero_lt_one.trans_le hAt)
  have hD1 : 1 ≤ D t := by
    dsimp [D]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hAt
  have hΦ1 : 1 ≤ Φ (B t) := slowComparison_one_le D B _
  have hΦD : Φ (B t) ≤ D t := by
    simpa only [max_eq_right hD1] using slowComparison_le D B ht
  have hsq : D t * D t = A t := Real.mul_self_sqrt (zero_le_one.trans hAt)
  have hle : D t ≤ A t / Φ (B t) := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hΦ1)).2
    calc
      D t * Φ (B t) ≤ D t * D t := mul_le_mul_of_nonneg_left hΦD hDpos.le
      _ = A t := hsq
  exact hDt.trans hle

/-- On any compact time interval, the circle maximum of a continuous
function along a continuous path is bounded above. No maximum-modulus
continuity or monotonicity theorem is required. -/
theorem path_maxModulus_locally_bounded {f : ℂ → ℂ} (hf : Continuous f)
    {γ : ℝ → ℂ} (hγ : Continuous γ) :
    ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, maxModulus f ‖γ t‖ ≤ C := by
  intro T
  have hrad : IsCompact ((fun t : ℝ => ‖γ t‖) '' Icc 0 T) :=
    isCompact_Icc.image hγ.norm
  obtain ⟨R, hR⟩ := hrad.bddAbove
  have him : IsCompact ((fun z : ℂ => ‖f z‖) '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall _ _).image hf.norm
  obtain ⟨C, hC⟩ := him.bddAbove
  refine ⟨C, fun t ht => ?_⟩
  unfold maxModulus
  haveI : Nonempty {z : ℂ // ‖z‖ = ‖γ t‖} := ⟨⟨γ t, rfl⟩⟩
  apply ciSup_le
  intro z
  apply hC
  refine ⟨(z : ℂ), ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, z.property]
  exact hR ⟨t, ht, rfl⟩

/-- The adaptive reading is positive once a path on which the numerator
diverges has been given. This is conditional on that path, not on a
comparison theorem; Boas's first-part result provides such a path for
transcendental entire functions in the classical setting. -/
theorem adaptive_comparison_of_path {f : ℂ → ℂ} (hf : Continuous f)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ)
    (hescape : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ u : ℝ, 1 ≤ Φ u) ∧ Tendsto Φ atTop atTop ∧
      Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop :=
  exists_adaptive_comparison (fun t => ‖f (γ t)‖) (fun t => maxModulus f ‖γ t‖)
    hescape (path_maxModulus_locally_bounded hf hγ.1)

end Erdos514.AdaptiveComparison
