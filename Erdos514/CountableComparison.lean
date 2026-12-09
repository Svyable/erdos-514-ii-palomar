module

public import Erdos514.PrescribedComparison

/-!
# A countable menu of prescribed comparisons is insufficient

For every countable family of divergent comparisons, one entire function
defeats every member of the family on every escaping path. The index
may be chosen after the entire function. This strengthens the
single-prescribed-comparison statement without changing its quantifiers
to the unrestricted adaptive positive statement.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Erdos514.CountableComparison

open DirectConstruction (IsUniversalPowerCounterexample)

/-- Include a candidate only once it exceeds its index. The cap ensures
the set is never empty. -/
def candidates (F : ℕ → ℝ → ℝ) (u : ℝ) : Set ℝ :=
  insert (max 1 u) {y | ∃ i : ℕ, (i : ℝ) ≤ F i u ∧ y = max 1 (F i u)}

noncomputable def diagonal (F : ℕ → ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf (candidates F u)

theorem candidates_nonempty (F : ℕ → ℝ → ℝ) (u : ℝ) :
    (candidates F u).Nonempty :=
  ⟨max 1 u, Set.mem_insert _ _⟩

theorem candidates_one_le {F : ℕ → ℝ → ℝ} {u y : ℝ}
    (hy : y ∈ candidates F u) : 1 ≤ y := by
  rcases Set.mem_insert_iff.mp hy with h | h
  · rw [h]
    exact le_max_left _ _
  · obtain ⟨i, _, rfl⟩ := h
    exact le_max_left _ _

theorem candidates_bddBelow (F : ℕ → ℝ → ℝ) (u : ℝ) :
    BddBelow (candidates F u) :=
  ⟨1, fun _ hy => candidates_one_le hy⟩

theorem diagonal_one_le (F : ℕ → ℝ → ℝ) (u : ℝ) :
    1 ≤ diagonal F u :=
  le_csInf (candidates_nonempty F u) (fun _ hy => candidates_one_le hy)

/-- Each of the countably many functions eventually dominates the diagonal. -/
theorem diagonal_eventually_le (F : ℕ → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (i : ℕ) :
    ∀ᶠ u in atTop, diagonal F u ≤ F i u := by
  filter_upwards [(hF i).eventually_ge_atTop (max 1 (i : ℝ))] with u hu
  have hi := (le_max_right (1 : ℝ) (i : ℝ)).trans hu
  have h1 := (le_max_left (1 : ℝ) (i : ℝ)).trans hu
  apply csInf_le (candidates_bddBelow F u)
  exact Set.mem_insert_of_mem _ ⟨i, hi, (max_eq_right h1).symm⟩

/-- Only finitely many indices can have candidate values below any
prescribed level, and all those functions eventually exceed the level. -/
theorem diagonal_tendsto (F : ℕ → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) :
    Tendsto (diagonal F) atTop atTop := by
  apply tendsto_atTop.2
  intro L
  obtain ⟨N, hN⟩ := exists_nat_ge L
  have hfin : ∀ᶠ u in atTop, ∀ i ∈ Finset.range N, L ≤ F i u := by
    exact (eventually_all_finset (Finset.range N)).2
      (fun i _ => (hF i).eventually_ge_atTop L)
  filter_upwards [eventually_ge_atTop L, hfin] with u hu hf
  apply le_csInf (candidates_nonempty F u)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with h | h
  · rw [h]
    exact hu.trans (le_max_right _ _)
  · obtain ⟨i, hi, rfl⟩ := h
    apply le_trans _ (le_max_right _ _)
    by_cases hlt : i < N
    · exact hf i (Finset.mem_range.mpr hlt)
    · have hNi : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.le_of_not_gt hlt)
      exact hN.trans (hNi.trans hi)

/-- Even allowing an index to be chosen after the entire function,
a countable preassigned menu cannot force a fast escaping path. -/
theorem countable_comparison (F : ℕ → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) :
    ∃ f : ℂ → ℂ, IsUniversalPowerCounterexample f ∧
      ∀ i : ℕ, ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
          ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) < η := by
  obtain ⟨f, hf, hsmall⟩ :=
    PrescribedComparison.prescribedComparison (diagonal F) (diagonal_tendsto F hF)
  refine ⟨f, hf, ?_⟩
  intro i γ hγ η hη T
  have hM : Tendsto (fun t => maxModulus f ‖γ t‖) atTop atTop :=
    hf.2.2.1.comp hγ.2
  obtain ⟨S, hS⟩ := eventually_atTop.1
    (hM.eventually (diagonal_eventually_le F hF i))
  obtain ⟨t, ht, hlt⟩ := hsmall γ hγ η hη (max T S)
  have hle := hS t ((le_max_right T S).trans ht)
  have hpos : 0 < diagonal F (maxModulus f ‖γ t‖) :=
    zero_lt_one.trans_le (diagonal_one_le F _)
  refine ⟨t, (le_max_left T S).trans ht, ?_⟩
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hpos hle).trans_lt hlt

end Erdos514.CountableComparison
