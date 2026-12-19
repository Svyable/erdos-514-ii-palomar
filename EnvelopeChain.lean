module

public import EnvelopeTopology

@[expose] public section

namespace Erdos514.TopologicalShadow

/-- Aggregate cutoff and slack of a finite chain. -/
def chainCost : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (N, s) :: rest =>
      (max N (chainCost rest).1, s + (chainCost rest).2)

/-- Existential intermediate witnesses for a finite resource chain. -/
def SlackChain : List (ℕ × ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | [], f, h => SlackTail 0 0 f h
  | (N, s) :: rest, f, h =>
      ∃ g, SlackTail N s f g ∧ SlackChain rest g h

/-- Exact elimination of every intermediate witness, with no loss in
the aggregate cutoff or slack. The empty chain is pointwise order. -/
theorem slackChain_factorization (costs : List (ℕ × ℕ)) (f h : ℕ → ℕ) :
    SlackChain costs f h ↔
      SlackTail (chainCost costs).1 (chainCost costs).2 f h := by
  induction costs generalizing f with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨N, s⟩
    change (∃ g, SlackTail N s f g ∧ SlackChain rest g h) ↔
      SlackTail (max N (chainCost rest).1) (s + (chainCost rest).2) f h
    rw [slackTail_factorization]
    constructor
    · rintro ⟨g, hg, hh⟩
      exact ⟨g, hg, (ih g).1 hh⟩
    · rintro ⟨g, hg, hh⟩
      exact ⟨g, hg, (ih g).2 hh⟩

#print axioms slackChain_factorization

end Erdos514.TopologicalShadow
