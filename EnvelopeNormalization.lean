module

public import Mathlib

@[expose] public section

namespace Erdos514.TopologicalShadow

/-- A sufficient abstract condition for uniform quantitative bounds.
This does not establish transport for the analytic objects of Erdős 514. -/
theorem uniform_bound_of_normalization
    {α : Type*}
    (μ : α → ℕ) (Q : α → ℝ) (N : α → α)
    (T : α → Prop) (C : ℝ)
    (hstep : ∀ x, ¬ T x → μ (N x) < μ x)
    (htransport : ∀ x, ¬ T x → Q x ≤ Q (N x))
    (hterminal : ∀ x, T x → Q x ≤ C) :
    ∀ x, Q x ≤ C := by
  classical
  have aux : ∀ n : ℕ, ∀ x : α, μ x = n → Q x ≤ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases ht : T x
      · exact hterminal x ht
      · have hd : μ (N x) < n := hx ▸ hstep x ht
        exact le_trans (htransport x ht) (ih _ hd _ rfl)
  intro x
  exact aux (μ x) x rfl

#print axioms uniform_bound_of_normalization

end Erdos514.TopologicalShadow
