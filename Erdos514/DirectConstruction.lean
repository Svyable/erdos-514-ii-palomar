module

public import Mathlib
public import Erdos514.Defs

/-!
# Direct alternating-exponential construction

The definitions encode the manuscript exactly, with zero-based indexing for
the summands. The predicate below is the precise target. The proof of that target is in
Erdos514.Transcendence, and the public Comparator wrapper is in Solution.
-/

@[expose] public section

open Filter Polynomial
open scoped BigOperators

attribute [local instance] Polynomial.algebraPi

namespace Erdos514.DirectConstruction

/-- The paper's λ₀ = 0 and λₙ = 2n(n+1)(λₙ₋₁+n). -/
def coefficient : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * (n + 1) * (n + 2) * (coefficient n + (n + 1))

/-- Zero-based sign: the first term has positive sign. -/
def sign (n : ℕ) : ℂ := if n % 2 = 0 then 1 else -1

/-- Zero-based term n corresponds to term n+1 in the paper. -/
noncomputable def term (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((coefficient (n + 1) : ℂ) *
    (sign n * z - ((n : ℂ) + 3 / 2)))

/-- The series; summability and differentiability are proof obligations. -/
noncomputable def counterexample (z : ℂ) : ℂ := ∑' n : ℕ, term n z

/-- Arbitrarily small ratios at arbitrarily late times, simultaneously for all powers. -/
def IsUniversalPowerCounterexample (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
    Tendsto (maxModulus f) atTop atTop ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        ∀ η : ℝ, 0 < η →
          ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
            ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε < η

/-- Theorem A's exact witness target. This definition asserts no proof. -/
def DirectConstructionGoal : Prop :=
  IsUniversalPowerCounterexample counterexample

/-- Theorem B's quantifier order: Φ is fixed before the function is chosen. -/
def PrescribedComparisonGoal : Prop :=
  ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop →
    ∃ f : ℂ → ℂ, IsUniversalPowerCounterexample f ∧
      ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        ∀ η : ℝ, 0 < η →
          ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
            ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖) < η

/-- A witness satisfying the stronger small-ratio property refutes part (iii). -/
theorem not_universal_fast_path_of_counterexample
    {f : ℂ → ℂ} (hf : IsUniversalPowerCounterexample f) :
    ¬ ∀ g : ℂ → ℂ, Differentiable ℂ g → Transcendental ℂ[X] g →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖g (γ t)‖ / maxModulus g ‖γ t‖ ^ ε) atTop atTop := by
  intro hall
  obtain ⟨hdiff, htrans, _, hsmall⟩ := hf
  obtain ⟨ε, hε, γ, hγ, hlim⟩ := hall f hdiff htrans
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 1)
  obtain ⟨t, ht, hlt⟩ := hsmall ε hε γ hγ 1 zero_lt_one T
  exact (not_lt_of_ge (hT t ht)) hlt

end Erdos514.DirectConstruction
