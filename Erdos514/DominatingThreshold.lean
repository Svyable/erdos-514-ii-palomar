module

public import Erdos514.CardinalSolution

/-!
# Dominating-family threshold for comparison menus

The upper reduction is unconditional. The lower reduction explicitly
takes a Hayman growth-envelope theorem as a hypothesis; it does not
postulate that theorem as an axiom. Cardinal arithmetic is in the
companion research note.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.DominatingThreshold

universe u

/-- A family of integer sequences is eventually dominating. -/
def Dominating {ι : Type u} (H : ι → ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ∃ i : ι, ∀ᶠ n in atTop, g n ≤ H i n

/-- A family of divergent comparisons works for every entire function. -/
def UniversalMenu {ι : Type u} (F : ι → ℝ → ℝ) : Prop :=
  (∀ i, Tendsto (F i) atTop atTop) ∧
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ i : ι, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
      Tendsto (fun t => ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop

/-- The discrete radial-envelope consequence of Hayman's theorem.
It is an explicit proposition, not an asserted theorem or axiom. -/
def HaymanEnvelope : Prop :=
  ∀ g : ℕ → ℕ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    Transcendental ℂ[X] f ∧ Tendsto (maxModulus f) atTop atTop ∧
    HasFiniteOrderOnAsymptoticPaths f ∧
    ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ maxModulus f (n : ℝ)

theorem exists_threshold (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (a : ℝ) :
    ∃ k : ℕ, ∀ u : ℝ, (k : ℝ) ≤ u → a ≤ Φ u := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hΦ.eventually_ge_atTop a)
  obtain ⟨k, hk⟩ := exists_nat_ge R
  exact ⟨k, fun u hu => hR u (hk.trans hu)⟩

noncomputable def threshold (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (a : ℝ) : ℕ :=
  Classical.choose (exists_threshold Φ hΦ a)

theorem threshold_spec (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (a u : ℝ)
    (hu : (threshold Φ hΦ a : ℝ) ≤ u) : a ≤ Φ u :=
  Classical.choose_spec (exists_threshold Φ hΦ a) u hu

def stepCandidates (h : ℕ → ℕ) (u : ℝ) : Set ℝ :=
  insert 1 {y | ∃ n : ℕ, ((max n (h n) : ℕ) : ℝ) ≤ u ∧ y = (n : ℝ)}

noncomputable def stepComparison (h : ℕ → ℕ) (u : ℝ) : ℝ :=
  sSup (stepCandidates h u)

theorem stepCandidates_nonempty (h : ℕ → ℕ) (u : ℝ) :
    (stepCandidates h u).Nonempty := ⟨1, Set.mem_insert _ _⟩

theorem stepCandidates_bddAbove (h : ℕ → ℕ) (u : ℝ) :
    BddAbove (stepCandidates h u) := by
  refine ⟨max 1 u, ?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with hy | hy
  · rw [hy]
    exact le_max_left _ _
  · obtain ⟨n, hn, rfl⟩ := hy
    have hcast : (n : ℝ) ≤ ((max n (h n) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left n (h n)
    exact hcast.trans (hn.trans (le_max_right _ _))

theorem stepComparison_one_le (h : ℕ → ℕ) (u : ℝ) :
    1 ≤ stepComparison h u :=
  le_csSup (stepCandidates_bddAbove h u) (Set.mem_insert _ _)

theorem stepComparison_tendsto (h : ℕ → ℕ) :
    Tendsto (stepComparison h) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  obtain ⟨n, hn⟩ := exists_nat_ge a
  refine eventually_atTop.2 ⟨((max n (h n) : ℕ) : ℝ), fun u hu => ?_⟩
  exact hn.trans (le_csSup (stepCandidates_bddAbove h u)
    (Set.mem_insert_of_mem _ ⟨n, hu, rfl⟩))

theorem stepComparison_mono (h : ℕ → ℕ) : Monotone (stepComparison h) := by
  intro a b hab
  apply csSup_le (stepCandidates_nonempty h a)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with hy | hy
  · rw [hy]
    exact stepComparison_one_le h b
  · obtain ⟨n, hn, rfl⟩ := hy
    exact le_csSup (stepCandidates_bddAbove h b)
      (Set.mem_insert_of_mem _ ⟨n, hn.trans hab, rfl⟩)

/-- Eventual domination of thresholds gives a global multiplicative
bound for the step comparison. -/
theorem stepComparison_bound (h : ℕ → ℕ) (Φ : ℝ → ℝ)
    (hΦ : Tendsto Φ atTop atTop) (hpos : ∀ u, 1 ≤ Φ u)
    (hdom : ∀ᶠ n : ℕ in atTop, threshold Φ hΦ (n : ℝ) ≤ h n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u, stepComparison h u ≤ K * Φ u := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdom
  let K : ℝ := max 1 (N : ℝ)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, fun u => ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hφ0 : 0 ≤ Φ u := zero_le_one.trans (hpos u)
  have hKle : K ≤ K * Φ u := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hpos u) hK0
  have hφle : Φ u ≤ K * Φ u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hφ0
  apply csSup_le (stepCandidates_nonempty h u)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with hy | hy
  · rw [hy]
    exact hK.trans hKle
  · obtain ⟨n, hn, rfl⟩ := hy
    by_cases hsmall : n < N
    · have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsmall.le
      exact hnN.trans ((le_max_right _ _).trans hKle)
    · have hth := hN n (Nat.le_of_not_gt hsmall)
      have hcast : (threshold Φ hΦ (n : ℝ) : ℝ) ≤
          ((max n (h n) : ℕ) : ℝ) := by
        exact_mod_cast hth.trans (le_max_right n (h n))
      exact (threshold_spec Φ hΦ (n : ℝ) u (hcast.trans hn)).trans hφle

/-- Every dominating family yields a universal menu of no larger size,
using the already verified adaptive comparison theorem. -/
theorem universal_of_dominating {ι : Type u} (H : ι → ℕ → ℕ)
    (hH : Dominating H) : UniversalMenu (fun i => stepComparison (H i)) := by
  refine ⟨fun i => stepComparison_tendsto (H i), ?_⟩
  intro f hf ht
  obtain ⟨γ, hγ, _, Φ, _, hpos, hΦ, hratio⟩ := adaptive_comparison f hf ht
  obtain ⟨i, hi⟩ := hH (fun n => threshold Φ hΦ (n : ℝ))
  obtain ⟨K, hK, hb⟩ := stepComparison_bound (H i) Φ hΦ hpos hi
  refine ⟨i, γ, hγ, ?_⟩
  apply tendsto_atTop.2
  intro L
  filter_upwards [hratio.eventually_ge_atTop (max 0 L * K)] with t ht'
  let B := maxModulus f ‖γ t‖
  have hP : 0 < stepComparison (H i) B :=
    zero_lt_one.trans_le (stepComparison_one_le (H i) B)
  have hφ : 0 < Φ B := zero_lt_one.trans_le (hpos B)
  have hKφ : 0 ≤ K * Φ B := mul_nonneg (zero_le_one.trans hK) hφ.le
  have hnum : max 0 L * K * Φ B ≤ ‖f (γ t)‖ :=
    (le_div_iff₀ hφ).mp ht'
  apply (le_div_iff₀ hP).2
  calc
    L * stepComparison (H i) B ≤ max 0 L * stepComparison (H i) B :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le
    _ ≤ max 0 L * (K * Φ B) :=
      mul_le_mul_of_nonneg_left (hb B) (le_max_left _ _)
    _ = max 0 L * K * Φ B := by ring
    _ ≤ _ := hnum

/-- Conversely a universal menu yields a dominating threshold family,
given the classical Hayman radial-envelope property. -/
theorem dominating_of_universal {ι : Type u} (F : ι → ℝ → ℝ)
    (hF : UniversalMenu F) (hayman : HaymanEnvelope) :
    Dominating (fun i n => threshold (F i) (hF.1 i)
      (Real.exp ((n : ℝ) ^ (n : ℝ)))) := by
  intro g
  obtain ⟨f, hf, ht, hM, hfin, henv⟩ := hayman g
  obtain ⟨i, γ, hγ, hratio⟩ := hF.2 f hf ht
  have hden : Tendsto (fun t => F i (maxModulus f ‖γ t‖)) atTop atTop :=
    (hF.1 i).comp (hM.comp hγ.2)
  have hescape : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    refine (hratio.atTop_mul_atTop₀ hden).congr' ?_
    filter_upwards [hden.eventually_gt_atTop 0] with t ht'
    exact div_mul_cancel₀ _ ht'.ne'
  obtain ⟨C, hC⟩ := hfin γ hγ hescape
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hC.and (hratio.eventually_ge_atTop 2))
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max C ‖γ T‖))
  refine ⟨i, ?_⟩
  filter_upwards [henv, eventually_ge_atTop N] with n hn hnN
  by_contra hnot
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hnall := hN.trans hncast
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hnall
  have hnC : C ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hnall)
  have hnT : ‖γ T‖ ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hnall)
  have hgth : (threshold (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ))) : ℝ) ≤
      (g n : ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hnot))
  have hFbig := threshold_spec (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ)))
    (maxModulus f (n : ℝ)) (hgth.trans hn)
  obtain ⟨t, htT, htr⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 hnT
  obtain ⟨hnum, htwo⟩ := hT t htT
  simp only at htr
  rw [htr] at hnum htwo
  have hpos : 0 < F i (maxModulus f (n : ℝ)) :=
    (Real.exp_pos _).trans_le hFbig
  have hnum' : ‖f (γ t)‖ ≤ F i (maxModulus f (n : ℝ)) :=
    hnum.trans ((Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hn1 hnC)).trans hFbig)
  have htwo' := (le_div_iff₀ hpos).mp htwo
  linarith

end Erdos514.DominatingThreshold
