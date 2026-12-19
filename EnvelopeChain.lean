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

/-- Eliminate a shared internal witness with two incoming and two outgoing
constraints. Every crossing pair must be retained. -/
theorem slackSpider_two_by_two
    (N M P Q s t a b : ℕ) (f g h k : ℕ → ℕ) :
    (∃ x : ℕ → ℕ, SlackTail N s f x ∧ SlackTail M t g x ∧
      SlackTail P a x h ∧ SlackTail Q b x k) ↔
    SlackTail (max N P) (s + a) f h ∧
    SlackTail (max N Q) (s + b) f k ∧
    SlackTail (max M P) (t + a) g h ∧
    SlackTail (max M Q) (t + b) g k := by
  constructor
  · rintro ⟨x, hf, hg, hh, hk⟩
    exact ⟨slackTail_comp hf hh, slackTail_comp hf hk,
      slackTail_comp hg hh, slackTail_comp hg hk⟩
  · rintro ⟨hfh, hfk, hgh, hgk⟩
    let x : ℕ → ℕ := fun n =>
      max (if N ≤ n then f n - s else 0)
          (if M ≤ n then g n - t else 0)
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro n hn
      have hx : f n - s ≤ x n := by
        dsimp [x]
        rw [if_pos hn]
        exact le_max_left _ _
      omega
    · intro n hn
      have hx : g n - t ≤ x n := by
        dsimp [x]
        rw [if_pos hn]
        exact le_max_right _ _
      omega
    · intro n hn
      change max (if N ≤ n then f n - s else 0)
        (if M ≤ n then g n - t else 0) ≤ h n + a
      apply max_le
      · split
        · have hb := hfh n (max_le (by assumption) hn)
          omega
        · omega
      · split
        · have hb := hgh n (max_le (by assumption) hn)
          omega
        · omega
    · intro n hn
      change max (if N ≤ n then f n - s else 0)
        (if M ≤ n then g n - t else 0) ≤ k n + b
      apply max_le
      · split
        · have hb := hfk n (max_le (by assumption) hn)
          omega
        · omega
      · split
        · have hb := hgk n (max_le (by assumption) hn)
          omega
        · omega

#print axioms slackSpider_two_by_two

end Erdos514.TopologicalShadow
