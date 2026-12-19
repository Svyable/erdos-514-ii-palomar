module

public import EnvelopeClassification

@[expose] public section

open Filter Set Polynomial
open scoped Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.LengthPublication
open Erdos514.EnvelopeWindows

/-- Pointwise coding in both directions, with the stronger little-o relation
on the constructive side and the weaker big-O relation on the obstruction side. -/
theorem envelope_coding :
    ∃ T : (ℂ → ℂ) → ℕ → ℕ,
      (∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∀ D : ℕ → ℕ, (∀ᶠ n in atTop, T f n ≤ D n) →
          LittleOEnvelope (stepEnvelope D) f) ∧
      (∀ (g : ℕ → ℕ) (H : ℝ → ℝ) (hp : EnvelopePositive H)
        (hw : ¬ PowerLowerBound H),
        BigOEnvelope H (entire (windowRadius g)) →
          ∀ᶠ n in atTop, g n ≤ ⌈weakPoint H hw n⌉₊) := by
  classical
  have hex : ∀ f : ℂ → ℂ, ∃ h : ℕ → ℕ,
      Differentiable ℂ f → Transcendental ℂ[X] f →
        ∀ D : ℕ → ℕ, (∀ᶠ n in atTop, h n ≤ D n) →
          LittleOEnvelope (stepEnvelope D) f := by
    intro f
    by_cases hf : Differentiable ℂ f
    · by_cases ht : Transcendental ℂ[X] f
      · obtain ⟨h, hh⟩ := exists_stepThreshold f hf ht
        exact ⟨h, fun _ _ => hh⟩
      · exact ⟨fun _ => 0, fun _ h => (ht h).elim⟩
    · exact ⟨fun _ => 0, fun h => (hf h).elim⟩
  choose T hT using hex
  refine ⟨T, hT, ?_⟩
  intro g H hp hw hB
  by_contra hn
  rw [not_eventually] at hn
  exact not_bigOEnvelope_window g hp hw (hn.mono fun n h => not_le.1 h) hB

#print axioms envelope_coding
end Erdos514.LengthPublication
