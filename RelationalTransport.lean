module

public import Mathlib

@[expose] public section

namespace Erdos514.RelationalTransport

/-- A reduction transports successful witnesses from Q to R. -/
def Reduction {A B C D : Type} (R : A → B → Prop) (Q : C → D → Prop) : Prop :=
  ∃ (p : A → C) (q : D → B), ∀ a d, Q (p a) d → R a (q d)

def Dominating {A B I : Type} (R : A → B → Prop) (s : I → B) : Prop :=
  ∀ a, ∃ i, R a (s i)

def Unbounded {A B I : Type} (R : A → B → Prop) (s : I → A) : Prop :=
  ∀ b, ∃ i, ¬ R (s i) b

/-- One reduction transports dominating families backward and unbounded
families forward, preserving the indexing type exactly. -/
theorem transport {A B C D I : Type} {R : A → B → Prop} {Q : C → D → Prop}
    (h : Reduction R Q) :
    ((∃ s : I → D, Dominating Q s) → ∃ t : I → B, Dominating R t) ∧
    ((∃ s : I → A, Unbounded R s) → ∃ t : I → C, Unbounded Q t) := by
  obtain ⟨p, q, hpq⟩ := h
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i => q (s i), ?_⟩
    intro a
    obtain ⟨i, hi⟩ := hs (p a)
    exact ⟨i, hpq a (s i) hi⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun i => p (s i), ?_⟩
    intro d
    obtain ⟨i, hi⟩ := hs (q d)
    exact ⟨i, fun hQ => hi (hpq (s i) d hQ)⟩

/-- Mutual reductions preserve every indexed feasibility threshold, including
empty and finite indexing types, before taking any cardinal infimum. -/
theorem indexed_equivalence {A B C D I : Type} {R : A → B → Prop}
    {Q : C → D → Prop} (h : Reduction R Q) (k : Reduction Q R) :
    ((∃ s : I → B, Dominating R s) ↔ ∃ t : I → D, Dominating Q t) ∧
    ((∃ s : I → A, Unbounded R s) ↔ ∃ t : I → C, Unbounded Q t) :=
  ⟨⟨(transport k).1, (transport h).1⟩,
    ⟨(transport h).2, (transport k).2⟩⟩

#print axioms transport
#print axioms indexed_equivalence

end Erdos514.RelationalTransport
