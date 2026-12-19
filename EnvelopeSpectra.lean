module

public import EnvelopeCoding
public import RelationalTransport

@[expose] public section

namespace Erdos514.LengthPublication
open Erdos514.RelationalTransport
open Filter
open scoped Topology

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

/-- The spectra identify the original cardinal-size sets, without any
new analytic argument or cardinal arithmetic. -/
theorem envelope_cardinal_spectra :
    weakMenuSizes = dominatingSizes ∧
    weakMenuSizesLittleO = dominatingSizes ∧
    noCommonWeakSizes = unboundedSizes ∧
    noCommonWeakSizesLittleO = unboundedSizes := by
  classical
  have domB (c : Cardinal.{0}) :
      c ∈ weakMenuSizes ↔ ∃ s : c.out → WeakObject, Dominating WeakBigORelation s := by
    constructor
    · rintro ⟨H, hH, hU⟩
      exact ⟨fun i => ⟨H i, hH i⟩, fun f => hU f.val f.property.1 f.property.2⟩
    · rintro ⟨s, hs⟩
      exact ⟨fun i => (s i).val, fun i => (s i).property,
        fun f hf ht => hs ⟨f, hf, ht⟩⟩
  have domL (c : Cardinal.{0}) :
      c ∈ weakMenuSizesLittleO ↔ ∃ s : c.out → WeakObject, Dominating WeakLittleORelation s := by
    constructor
    · rintro ⟨H, hH, hU⟩
      exact ⟨fun i => ⟨H i, hH i⟩, fun f => hU f.val f.property.1 f.property.2⟩
    · rintro ⟨s, hs⟩
      exact ⟨fun i => (s i).val, fun i => (s i).property,
        fun f hf ht => hs ⟨f, hf, ht⟩⟩
  have unB (c : Cardinal.{0}) :
      c ∈ noCommonWeakSizes ↔ ∃ s : c.out → EntireObject, Unbounded WeakBigORelation s := by
    constructor
    · rintro ⟨F, hF, hno⟩
      exact ⟨fun i => ⟨F i, hF i⟩, fun H => hno H.val H.property.1 H.property.2⟩
    · rintro ⟨s, hs⟩
      exact ⟨fun i => (s i).val, fun i => (s i).property,
        fun H hp hw => hs ⟨H, hp, hw⟩⟩
  have unL (c : Cardinal.{0}) :
      c ∈ noCommonWeakSizesLittleO ↔ ∃ s : c.out → EntireObject, Unbounded WeakLittleORelation s := by
    constructor
    · rintro ⟨F, hF, hno⟩
      exact ⟨fun i => ⟨F i, hF i⟩, fun H => hno H.val H.property.1 H.property.2⟩
    · rintro ⟨s, hs⟩
      exact ⟨fun i => (s i).val, fun i => (s i).property,
        fun H hp hw => hs ⟨H, hp, hw⟩⟩
  have unN (c : Cardinal.{0}) :
      (∃ s : c.out → (ℕ → ℕ), Unbounded EventualDomination s) ↔ c ∈ unboundedSizes := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, fun D => ?_⟩
      obtain ⟨i, hi⟩ := hs D
      change ¬ (∀ᶠ n in Filter.atTop, s i n ≤ D n) at hi
      rw [Filter.not_eventually] at hi
      exact ⟨i, hi.mono fun n hn => not_le.1 hn⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, fun D => ?_⟩
      obtain ⟨i, hi⟩ := hs D
      refine ⟨i, ?_⟩
      change ¬ (∀ᶠ n in Filter.atTop, s i n ≤ D n)
      rw [Filter.not_eventually]
      exact hi.mono fun n hn => not_le.2 hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext c
    exact (domB c).trans (envelope_indexed_spectra c.out).1.1
  · ext c
    exact (domL c).trans (envelope_indexed_spectra c.out).2.1
  · ext c
    exact (unB c).trans ((envelope_indexed_spectra c.out).1.2.trans (unN c))
  · ext c
    exact (unL c).trans ((envelope_indexed_spectra c.out).2.2.trans (unN c))

#print axioms envelope_cardinal_spectra

/-- The original cardinal conclusions now follow by rewriting the spectra. -/
theorem theoremBC_via_transport :
    (minimumWeakMenuCardinal = minimumDominatingCardinal ∧
      minimumWeakMenuCardinalLittleO = minimumDominatingCardinal) ∧
    (minimumNoCommonWeakCardinal = boundingNumber ∧
      minimumNoCommonWeakCardinalLittleO = boundingNumber) := by
  obtain ⟨hB, hL, hU, hUL⟩ := envelope_cardinal_spectra
  exact ⟨⟨congrArg sInf hB, congrArg sInf hL⟩,
    ⟨congrArg sInf hU, congrArg sInf hUL⟩⟩

#print axioms theoremBC_via_transport

end Erdos514.LengthPublication
