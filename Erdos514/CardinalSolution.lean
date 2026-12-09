module

public import Erdos514
public import DirectProof
public import Erdos514.PrescribedComparison
public import Erdos514.ImportedPartI.Main
public import Erdos514.AdaptiveComparison
public import Erdos514.Liminf

@[expose] public section

open Filter Polynomial

attribute [local instance] Polynomial.algebraPi

namespace Erdos514

theorem not_exists_fast_path {f : ℂ → ℂ} (hM : Tendsto (maxModulus f) atTop atTop)
    (hinf : IsOfInfiniteOrder f) (hfin : HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
      Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  FastPath.not_exists_fast_path hM hinf hfin

theorem parts_iii_of_hayman
    (hayman : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  FastPath.parts_iii_of_hayman hayman

/-- The unconditional negative answer to the power-comparison question. -/
theorem not_parts_iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  DirectConstruction.not_parts_iii

/-- A prescribed divergent comparison cannot work universally;
the witness also defeats every positive power. -/
theorem prescribed_comparison :
    ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop →
      ∃ f : ℂ → ℂ,
        (Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
          Tendsto (maxModulus f) atTop atTop ∧
          ∀ ε : ℝ, 0 < ε →
            ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
              ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
                ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε < η) ∧
        ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
          ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
            ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖) < η :=
  PrescribedComparison.prescribedComparison

/-- No divergent comparison fixed independently of the entire function
can force a fast path for every transcendental entire function. -/
theorem not_exists_universal_comparison :
    ¬ ∃ Φ : ℝ → ℝ, Tendsto Φ atTop atTop ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
          Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  rintro ⟨Φ, hΦ, hall⟩
  obtain ⟨f, ⟨hdiff, htrans, _, _⟩, hsmall⟩ := prescribed_comparison Φ hΦ
  obtain ⟨γ, hγ, hlim⟩ := hall f hdiff htrans
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 1)
  obtain ⟨t, ht, hlt⟩ := hsmall γ hγ 1 zero_lt_one T
  exact (not_lt_of_ge (hT t ht)) hlt

/-- The adaptive reading, with a nondecreasing divergent comparison
chosen after the entire function. The same path has superpolynomial growth. -/
theorem adaptive_comparison :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t ↦ ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ u : ℝ, 1 ≤ Φ u) ∧ Tendsto Φ atTop atTop ∧
          Tendsto (fun t ↦ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  intro f hf htrans
  have hnp : ¬ ∃ p : ℂ[X], ∀ z, f z = p.eval z := by
    rintro ⟨p, hp⟩
    apply htrans
    refine ⟨X - C p, X_sub_C_ne_zero p, ?_⟩
    funext z
    simp [hp z]
  obtain ⟨γ, hc, hinf, hpoly⟩ := ImportedPartI.erdos_514 f ⟨hf, hnp⟩
  have hγ : IsPathToInfinity γ := ⟨hc, hinf⟩
  have hescape : Tendsto (fun t ↦ ‖f (γ t)‖) atTop atTop := by
    simpa using hpoly 0
  obtain ⟨Φ, hm, hp, hΦ, hratio⟩ :=
    AdaptiveComparison.adaptive_comparison_of_path hf.continuous hγ hescape
  exact ⟨γ, hγ, hpoly, Φ, hm, hp, hΦ, hratio⟩

/-- A single witness defeats all powers and all functions in a countable
preassigned menu. Each quotient is below every positive bound at arbitrarily
late times. (`Filter.liminf q atTop = 0` in `ℝ` would also hold when `q`
tends to infinity, by the `sSup` junk value.) -/
theorem countable_comparison_liminf :
    ∀ F : ℕ → ℝ → ℝ, (∀ i, Tendsto (F i) atTop atTop) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
        Tendsto (maxModulus f) atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
          ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε < η) ∧
        ∀ i : ℕ, ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
          ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) < η := by
  intro F hF
  obtain ⟨f, ⟨hd, ht, hM, hpower⟩, hsmall⟩ := CountableComparison.countable_comparison F hF
  refine ⟨f, hd, ht, hM, ?_, ?_⟩
  · intro ε hε γ hγ
    exact Liminf.frequently_small (hpower ε hε γ hγ)
  · intro i γ hγ
    exact Liminf.frequently_small (hsmall i γ hγ)

/-- The prescribed-comparison result in exactly the lower-limit form of the paper. -/
theorem prescribed_comparison_liminf :
    ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
        Tendsto (maxModulus f) atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
          ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε < η) ∧
        ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
          ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖) < η := by
  intro Φ hΦ
  obtain ⟨f, hd, ht, hM, hpower, hsmall⟩ :=
    countable_comparison_liminf (fun _ => Φ) (fun _ => hΦ)
  exact ⟨f, hd, ht, hM, hpower, hsmall 0⟩

/-- Choosing the comparison after f from a fixed countable menu is insufficient. -/
theorem not_exists_countable_comparison_menu :
    ¬ ∃ F : ℕ → ℝ → ℝ, (∀ i, Tendsto (F i) atTop atTop) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∃ i : ℕ, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
          Tendsto (fun t => ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop := by
  rintro ⟨F, hF, hall⟩
  obtain ⟨f, ⟨hd, ht, _, _⟩, hsmall⟩ := CountableComparison.countable_comparison F hF
  obtain ⟨i, γ, hγ, hlim⟩ := hall f hd ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 1)
  obtain ⟨t, ht, hlt⟩ := hsmall i γ hγ 1 zero_lt_one T
  exact (not_lt_of_ge (hT t ht)) hlt

end Erdos514
