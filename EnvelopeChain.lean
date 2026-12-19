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
        rw [ite_eq_left hn]
        exact le_max_left _ _
      omega
    · intro n hn
      have hx : g n - t ≤ x n := by
        dsimp [x]
        rw [ite_eq_left hn]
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

/-- Exact elimination of one vertex with arbitrary finite incoming and
outgoing families. Empty families are allowed. -/
theorem slackSpider_finite {I J : Type} [Fintype I]
    (N s : I → ℕ) (M t : J → ℕ)
    (f : I → ℕ → ℕ) (h : J → ℕ → ℕ) :
    (∃ x : ℕ → ℕ, (∀ i, SlackTail (N i) (s i) (f i) x) ∧
      (∀ j, SlackTail (M j) (t j) x (h j))) ↔
    ∀ i j, SlackTail (max (N i) (M j)) (s i + t j) (f i) (h j) := by
  classical
  constructor
  · rintro ⟨x, hx, hy⟩ i j
    exact slackTail_comp (hx i) (hy j)
  · intro hb
    let demand (i : I) (n : ℕ) := if N i ≤ n then f i n - s i else 0
    let x (n : ℕ) := Finset.univ.sup (fun i : I => demand i n)
    refine ⟨x, ?_, ?_⟩
    · intro i n hn
      have hx : demand i n ≤ x n := Finset.le_sup (f := fun i : I => demand i n)
        (Finset.mem_univ i)
      simp only [demand, ite_eq_left hn] at hx
      omega
    · intro j n hn
      change Finset.univ.sup (fun i : I => demand i n) ≤ h j n + t j
      apply Finset.sup_le
      intro i hi
      by_cases hN : N i ≤ n
      · have hh := hb i j n (max_le hN hn)
        simp only [demand, ite_eq_left hN]
        omega
      · simp [demand, hN]

#print axioms slackSpider_finite

end Erdos514.TopologicalShadow
