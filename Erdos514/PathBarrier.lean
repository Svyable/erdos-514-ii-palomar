module

public import Mathlib
public import Erdos514.Defs

/-!
# The geometric obstruction, independent of the analytic construction.

Two opposite semicircle barriers above the starting radius of a path,
together with an imaginary-axis barrier, force a small value. This lemma
does not assume monotonicity, smoothness, or rectifiability of the path.
-/

@[expose] public section

open Filter Set

namespace Erdos514.DirectConstruction

theorem axis_or_semicircle {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ)
    (T a b : ℝ) (ha : ‖γ T‖ ≤ a) (hb : ‖γ T‖ ≤ b) :
    (∃ t ≥ T, (γ t).re = 0) ∨
    (∃ t ≥ T, ‖γ t‖ = a ∧ (γ t).re ≤ 0) ∨
    (∃ t ≥ T, ‖γ t‖ = b ∧ 0 ≤ (γ t).re) := by
  obtain ⟨u, hu, hru⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 ha
  obtain ⟨v, hv, hrv⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 hb
  by_cases hlu : (γ u).re ≤ 0
  · exact Or.inr (Or.inl ⟨u, hu, hru, hlu⟩)
  by_cases hrv' : 0 ≤ (γ v).re
  · exact Or.inr (Or.inr ⟨v, hv, hrv, hrv'⟩)
  have hc : Continuous (fun t : ℝ => (γ t).re) := Complex.continuous_re.comp hγ.1
  obtain ⟨t, ht, hzero⟩ := isPreconnected_Ici.intermediate_value₂ hv hu
    hc.continuousOn (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici T))
    (le_of_lt (lt_of_not_ge hrv')) (le_of_lt (lt_of_not_ge hlu))
  exact Or.inl ⟨t, ht, hzero⟩

/-- If the axis and two sufficiently large opposite semicircles have small
values, every tail of every escaping path contains a small value. The axis
bound is only needed on that tail. -/
theorem arbitrarily_small_on_path {q : ℂ → ℝ} {γ : ℝ → ℂ}
    (hγ : IsPathToInfinity γ) (η : ℝ)
    (haxis : ∀ᶠ t in atTop, (γ t).re = 0 → q (γ t) < η)
    (hleft : ∀ R : ℝ, ∃ a : ℝ, R ≤ a ∧
      ∀ z : ℂ, ‖z‖ = a → z.re ≤ 0 → q z < η)
    (hright : ∀ R : ℝ, ∃ b : ℝ, R ≤ b ∧
      ∀ z : ℂ, ‖z‖ = b → 0 ≤ z.re → q z < η) :
    ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ q (γ t) < η := by
  intro T
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 haxis
  let S := max T T₀
  obtain ⟨a, ha, hA⟩ := hleft ‖γ S‖
  obtain ⟨b, hb, hB⟩ := hright ‖γ S‖
  rcases axis_or_semicircle hγ S a b ha hb with h | h | h
  · obtain ⟨t, ht, hz⟩ := h
    exact ⟨t, (le_max_left T T₀).trans ht, hT₀ t ((le_max_right T T₀).trans ht) hz⟩
  · obtain ⟨t, ht, hr, hs⟩ := h
    exact ⟨t, (le_max_left T T₀).trans ht, hA _ hr hs⟩
  · obtain ⟨t, ht, hr, hs⟩ := h
    exact ⟨t, (le_max_left T T₀).trans ht, hB _ hr hs⟩

end Erdos514.DirectConstruction
