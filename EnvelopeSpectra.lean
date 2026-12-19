module

public import EnvelopeCoding
public import RelationalTransport

@[expose] public section

namespace Erdos514.LengthPublication
open Erdos514.RelationalTransport

/-- All indexed feasibility spectra agree, not merely their minima. -/
theorem envelope_indexed_spectra (I : Type) :
    (((∃ s : I → WeakObject, Dominating WeakBigORelation s) ↔
      ∃ s : I → (ℕ → ℕ), Dominating EventualDomination s) ∧
     ((∃ s : I → EntireObject, Unbounded WeakBigORelation s) ↔
      ∃ s : I → (ℕ → ℕ), Unbounded EventualDomination s)) ∧
    (((∃ s : I → WeakObject, Dominating WeakLittleORelation s) ↔
      ∃ s : I → (ℕ → ℕ), Dominating EventualDomination s) ∧
     ((∃ s : I → EntireObject, Unbounded WeakLittleORelation s) ↔
      ∃ s : I → (ℕ → ℕ), Unbounded EventualDomination s)) := by
  obtain ⟨hB, kB, hL, kL⟩ := envelope_relational_equivalence
  exact ⟨indexed_equivalence hB kB, indexed_equivalence hL kL⟩

#print axioms envelope_indexed_spectra

end Erdos514.LengthPublication
