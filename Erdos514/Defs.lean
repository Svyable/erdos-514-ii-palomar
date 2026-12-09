module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Erdős Problem 514

The four definitions below are copied with unchanged bodies from
FormalConjectures/ErdosProblems/514.lean, as submitted in
google-deepmind/formal-conjectures#8514 (Apache-2.0, The Formal Conjectures Authors).
Ported via the supplied Palomar project.
-/

@[expose] public section

open Filter

namespace Erdos514

/-- A continuous path escaping to infinity. -/
def IsPathToInfinity (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t ↦ ‖γ t‖) atTop atTop

/-- Maximum modulus on the circle of radius r. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

/-- Infinite order, expressed by arbitrarily large maximum-modulus values. -/
def IsOfInfiniteOrder (f : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, ∃ᶠ r in atTop, Real.exp (r ^ C) < maxModulus f r

/-- Finite order along each escaping path on which the modulus tends to infinity. -/
def HasFiniteOrderOnAsymptoticPaths (f : ℂ → ℂ) : Prop :=
  ∀ γ, IsPathToInfinity γ → Tendsto (fun t ↦ ‖f (γ t)‖) atTop atTop →
    ∃ C : ℝ, ∀ᶠ t in atTop, ‖f (γ t)‖ ≤ Real.exp (‖γ t‖ ^ C)

end Erdos514
