module

public import Lean

@[expose] public section

namespace Erdos514.RecursiveEnvelope

def SlackTail (N s : Nat) (f g : Nat → Nat) : Prop :=
  ∀ n ≥ N, f n ≤ g n + s

theorem slackTail_comp {N M s t : Nat} {f g h : Nat → Nat}
    (hf : SlackTail N s f g) (hg : SlackTail M t g h) :
    SlackTail (max N M) (s + t) f h := by
  intro n hn
  have h1 := hf n (Nat.le_trans (Nat.le_max_left N M) hn)
  have h2 := hg n (Nat.le_trans (Nat.le_max_right N M) hn)
  omega

/-- Exact elimination of the intermediate witness. Before the second
cutoff the upper constraint is absent; afterwards the first constraint
is either absent or follows from the combined certificate. -/
theorem slackTail_factorization (N M s t : Nat) (f h : Nat → Nat) :
    SlackTail (max N M) (s + t) f h ↔
      ∃ g : Nat → Nat, SlackTail N s f g ∧ SlackTail M t g h := by
  constructor
  · intro hf
    refine ⟨fun n => if N ≤ n then f n - s else 0, ?_, ?_⟩
    · intro n hn
      simp only [ite_eq_left hn]
      omega
    · intro n hn
      by_cases hN : N ≤ n
      · have hb := hf n (Nat.max_le.mpr ⟨hN, hn⟩)
        simp only [ite_eq_left hN]
        omega
      · simp [hN]
  · rintro ⟨g, hg, hh⟩
    exact slackTail_comp hg hh

/-- Truncated subtraction is the least pointwise witness satisfying
the first tail constraint. -/
theorem slackTail_least_witness (N s : Nat) (f g : Nat → Nat) :
    SlackTail N s f g ↔
      ∀ n, (if N ≤ n then f n - s else 0) ≤ g n := by
  constructor
  · intro hf n
    by_cases hn : N ≤ n
    · have hb := hf n hn
      simp only [ite_eq_left hn]
      omega
    · simp [hn]
  · intro hg n hn
    have hb := hg n
    simp only [ite_eq_left hn] at hb
    omega

abbrev SlackLeg := Nat × Nat × (Nat → Nat)
def slackNeed (a : SlackLeg) (n : Nat) : Nat :=
  if a.1 ≤ n then a.2.2 n - a.2.1 else 0
def spiderNeed : List SlackLeg → Nat → Nat
  | [], _ => 0
  | a :: as, n => max (slackNeed a n) (spiderNeed as n)
theorem spiderNeed_le (as : List SlackLeg) (n k : Nat) :
    spiderNeed as n ≤ k ↔ ∀ a ∈ as, slackNeed a n ≤ k := by
  induction as with
  | nil => simp [spiderNeed]
  | cons a as ih => simp [spiderNeed, Nat.max_le, ih]
theorem spiderNeed_least (as : List SlackLeg) (g : Nat → Nat) :
    (∀ a ∈ as, SlackTail a.1 a.2.1 a.2.2 g) ↔
      ∀ n, spiderNeed as n ≤ g n := by
  constructor
  · intro hg n
    apply (spiderNeed_le as n (g n)).mpr
    intro a ha
    exact (slackTail_least_witness a.1 a.2.1 a.2.2 g).mp (hg a ha) n
  · intro hg a ha
    apply (slackTail_least_witness a.1 a.2.1 a.2.2 g).mpr
    intro n
    exact (spiderNeed_le as n (g n)).mp (hg n) a ha
theorem slackSpider_finite (ins outs : List SlackLeg) :
    (∃ g : Nat → Nat, (∀ a ∈ ins, SlackTail a.1 a.2.1 a.2.2 g) ∧
      (∀ b ∈ outs, SlackTail b.1 b.2.1 g b.2.2)) ↔
    (∀ a ∈ ins, ∀ b ∈ outs,
      SlackTail (max a.1 b.1) (a.2.1 + b.2.1) a.2.2 b.2.2) := by
  constructor
  · rintro ⟨g, hi, ho⟩ a ha b hb
    exact slackTail_comp (hi a ha) (ho b hb)
  · intro pairs
    refine ⟨spiderNeed ins, (spiderNeed_least ins _).mpr (fun _ => Nat.le_refl _), ?_⟩
    intro b hb n hn
    apply (spiderNeed_le ins n _).mpr
    intro a ha
    obtain ⟨g, h₁, h₂⟩ :=
      (slackTail_factorization a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2).mp (pairs a ha b hb)
    exact Nat.le_trans ((slackTail_least_witness a.1 a.2.1 a.2.2 g).mp h₁ n) (h₂ n hn)
theorem spider_omitted_crossing_control :
    (∃ g : Nat → Nat, SlackTail 0 0 (fun _ => 0) g ∧
      SlackTail 0 0 g (fun _ => 0)) ∧
    ¬ (∃ g : Nat → Nat, SlackTail 0 0 (fun _ => 0) g ∧
      SlackTail 0 0 (fun _ => 1) g ∧ SlackTail 0 0 g (fun _ => 0)) := by
  constructor
  · exact ⟨fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  · rintro ⟨g, _, hi, ho⟩
    have hp := slackTail_comp hi ho
    have hbad : (1 : Nat) ≤ 0 := hp 0 (by decide)
    omega
#print axioms spiderNeed_least
#print axioms slackSpider_finite
#print axioms spider_omitted_crossing_control

end Erdos514.RecursiveEnvelope
