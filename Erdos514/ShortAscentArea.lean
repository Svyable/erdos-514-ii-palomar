module

public import Mathlib
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Independent pieces of the truncated-annulus proof of short ascent.
The area budget uses the actual real Jacobian change-of-variables theorem;
the specialized polar/radial inequalities and Hall lemma remain to prove. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Erdos514.ShortAscent

/-- If the two exceptional sets have combined angular measure strictly
less than the good-ray set, a direction survives both. This abstract
statement does not require measurability of the sets. -/
theorem exists_good_direction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G A B : Set X)
    (h : μ A + μ B < μ G) :
    ∃ x ∈ G, x ∉ A ∧ x ∉ B := by
  classical
  by_contra hn
  have hs : G ⊆ A ∪ B := by
    intro x hx
    by_contra hnot
    have ha : x ∉ A := fun hA => hnot (Or.inl hA)
    have hb : x ∉ B := fun hB => hnot (Or.inr hB)
    exact hn ⟨x, hx, ha, hb⟩
  exact (not_le_of_gt h) ((measure_mono hs).trans (measure_union_le A B))

/-- The injective Jacobian formula gives the precise area budget for a
nonnegative metric in the image. Unlike a maximal-function estimate,
this applies to arbitrary truncated metrics, including annular weights
and disk indicators. Real derivatives are explicit. -/
theorem injective_area_budget {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ}
    {s t : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hi : InjOn f s) (hst : f '' s ⊆ t) (g : ℂ → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂volume) ≤
      ∫⁻ y in t, g y ∂volume := by
  rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure ℂ) hs hd hi g]
  exact lintegral_mono_set hst

/-- Any set on which a measurable energy exceeds a positive finite
threshold has measure bounded by total energy divided by the threshold. -/
theorem exceptional_measure_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E : X → ℝ≥0∞} (hE : AEMeasurable E μ)
    {A : Set X} {c B : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hbudget : (∫⁻ x, E x ∂μ) ≤ B) (hbad : ∀ x ∈ A, c ≤ E x) :
    μ A ≤ B / c := by
  calc
    μ A ≤ μ {x | c ≤ E x} := measure_mono hbad
    _ ≤ (∫⁻ x, E x ∂μ) / c := meas_ge_le_lintegral_div hE hc hct
    _ ≤ B / c := by gcongr

/-- Two energy budgets suffice to select an angle satisfying both
strict energy bounds and belonging to the prescribed good-ray set. -/
theorem exists_direction_of_two_budgets {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Set X) {E₁ E₂ : X → ℝ≥0∞}
    (hE₁ : AEMeasurable E₁ μ) (hE₂ : AEMeasurable E₂ μ)
    {c₁ c₂ B₁ B₂ : ℝ≥0∞}
    (hc₁ : c₁ ≠ 0) (hct₁ : c₁ ≠ ⊤) (hc₂ : c₂ ≠ 0) (hct₂ : c₂ ≠ ⊤)
    (hb₁ : (∫⁻ x, E₁ x ∂μ) ≤ B₁) (hb₂ : (∫⁻ x, E₂ x ∂μ) ≤ B₂)
    (hsmall : B₁/c₁ + B₂/c₂ < μ G) :
    ∃ x ∈ G, E₁ x < c₁ ∧ E₂ x < c₂ := by
  have h₁ : μ {x | c₁ ≤ E₁ x} ≤ B₁/c₁ :=
    exceptional_measure_le μ hE₁ hc₁ hct₁ hb₁ (fun _ hx => hx)
  have h₂ : μ {x | c₂ ≤ E₂ x} ≤ B₂/c₂ :=
    exceptional_measure_le μ hE₂ hc₂ hct₂ hb₂ (fun _ hx => hx)
  obtain ⟨x, hx, hx₁, hx₂⟩ := exists_good_direction μ G
    {x | c₁ ≤ E₁ x} {x | c₂ ≤ E₂ x} ((add_le_add h₁ h₂).trans_lt hsmall)
  exact ⟨x, hx, lt_of_not_ge hx₁, lt_of_not_ge hx₂⟩

end Erdos514.ShortAscent
