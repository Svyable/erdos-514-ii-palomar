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
/-- Both relations have the same four-map reduction to eventual domination.
The subtype boundaries enforce admissibility of every transported witness. -/
def EntireObject := {f : ℂ → ℂ // Differentiable ℂ f ∧ Transcendental ℂ[X] f}

def WeakObject := {H : ℝ → ℝ // EnvelopePositive H ∧ ¬ PowerLowerBound H}

theorem envelope_four_maps :
    ∃ (T : EntireObject → ℕ → ℕ) (S : (ℕ → ℕ) → WeakObject)
      (F : (ℕ → ℕ) → EntireObject) (W : WeakObject → ℕ → ℕ),
      (∀ f D, (∀ᶠ n in atTop, T f n ≤ D n) →
        LittleOEnvelope (S D).val f.val) ∧
      (∀ g H, BigOEnvelope H.val (F g).val →
        ∀ᶠ n in atTop, g n ≤ W H n) := by
  obtain ⟨T, hT, hW⟩ := envelope_coding
  refine ⟨fun f => T f.val,
    fun D => ⟨stepEnvelope D, stepEnvelope_pos D, stepEnvelope_weak D⟩,
    fun g => ⟨entire (windowRadius g), differentiable_entire (windowRadius_pos g),
      transcendental_entire (windowRadius_pos g)⟩,
    fun H n => ⌈weakPoint H.val H.property.2 n⌉₊, ?_, ?_⟩
  · intro f D h
    exact hT f.val f.property.1 f.property.2 D h
  · intro g H h
    exact hW g H.val H.property.1 H.property.2 h

#print axioms envelope_four_maps

/-- Relational reduction: a pair of maps transports every successful witness. -/
def EnvelopeReduction {A B C D : Type} (R : A → B → Prop)
    (Q : C → D → Prop) : Prop :=
  ∃ (p : A → C) (q : D → B), ∀ a d, Q (p a) d → R a (q d)

def EventualDomination (g h : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, g n ≤ h n

def WeakBigORelation (f : EntireObject) (H : WeakObject) : Prop :=
  BigOEnvelope H.val f.val

def WeakLittleORelation (f : EntireObject) (H : WeakObject) : Prop :=
  LittleOEnvelope H.val f.val

theorem envelope_relational_equivalence :
    EnvelopeReduction WeakBigORelation EventualDomination ∧
    EnvelopeReduction EventualDomination WeakBigORelation ∧
    EnvelopeReduction WeakLittleORelation EventualDomination ∧
    EnvelopeReduction EventualDomination WeakLittleORelation := by
  obtain ⟨T, S, F, W, hTS, hFW⟩ := envelope_four_maps
  exact ⟨⟨T, S, fun f D h => bigOEnvelope_of_littleOEnvelope (hTS f D h)⟩,
    ⟨F, W, hFW⟩, ⟨T, S, hTS⟩,
    ⟨F, W, fun g H h => hFW g H (bigOEnvelope_of_littleOEnvelope h)⟩⟩

#print axioms envelope_relational_equivalence

end Erdos514.LengthPublication
