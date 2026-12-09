module

public import Mathlib

/-! Hall L12–L13: transfer a uniform truncated-disk estimate to whole
rays and retain the good-angle measure budget. The strict modulus event
works at zeros, and monotone continuity of outer measure avoids any
measurability hypothesis in the transfer itself. The finite-disk Hall
estimate is an explicit premise, not an axiom. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Erdos514.HallTruncation

/-- Directions with some strict deficit at a nonnegative radius below R. -/
def badBelow {X : Type*} (v : ℝ → X → ℝ) (a R : ℝ) : Set X :=
  {θ | ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ v r θ < a}

theorem badBelow_mono {X : Type*} (v : ℝ → X → ℝ) (a : ℝ) :
    Monotone (badBelow v a) := by
  intro R S h θ hθ
  obtain ⟨r, hr, hR, hv⟩ := hθ
  exact ⟨r, hr, hR.trans_le h, hv⟩

/-- A cofinal sequence of truncations exhausts every bad direction. -/
theorem badBelow_iUnion {X : Type*} (v : ℝ → X → ℝ) (a : ℝ)
    {t : ℕ → ℝ} (ht : ∀ n, t n ≤ 1)
    (hcofinal : ∀ r : ℝ, r < 1 → ∃ n, r < t n) :
    (⋃ n, badBelow v a (t n)) = badBelow v a 1 := by
  ext θ
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact badBelow_mono v a (ht n) hn
  · rintro ⟨r, hr, hr1, hv⟩
    obtain ⟨n, hn⟩ := hcofinal r hr1
    exact mem_iUnion.mpr ⟨n, ⟨r, hr, hn, hv⟩⟩

/-- Actual convergence to 1 supplies the required cofinality. -/
theorem cofinal_of_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) :
    ∀ r : ℝ, r < 1 → ∃ n, r < t n := by
  intro r hr
  exact (ht.eventually (Ioi_mem_nhds hr)).exists

/-- No loss in the uniform bound, even for nonmeasurable exceptional
sets: Mathlib's monotone-union identity holds for outer measure. -/
theorem measure_badBelow_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : ℝ → X → ℝ) (a : ℝ) {t : ℕ → ℝ}
    (hm : Monotone t) (ht : ∀ n, t n ≤ 1)
    (hc : Tendsto t atTop (𝓝 1)) {K : ℝ≥0∞}
    (hK : ∀ n, μ (badBelow v a (t n)) ≤ K) :
    μ (badBelow v a 1) ≤ K := by
  have hmon : Monotone (fun n => badBelow v a (t n)) := (badBelow_mono v a).comp hm
  rw [← badBelow_iUnion v a ht (cofinal_of_tendsto hc), hmon.measure_iUnion]
  exact iSup_le hK

noncomputable def radialModulus (g : ℂ → ℂ) (r θ : ℝ) : ℝ :=
  ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- Rescaling a holomorphic function on the unit disk corresponds
exactly to shortening the original radial interval. Neither continuity
nor holomorphicity is needed for this algebraic identity. -/
theorem badBelow_rescale (g : ℂ → ℂ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    badBelow (radialModulus (fun z => g ((t : ℂ) * z))) a 1 =
      badBelow (radialModulus g) a t := by
  have hs (r θ : ℝ) :
      radialModulus (fun z => g ((t : ℂ) * z)) r θ =
        radialModulus g (t * r) θ := by
    simp [radialModulus, Complex.ofReal_mul, mul_assoc]
  ext θ
  constructor
  · rintro ⟨r, hr, hr1, hv⟩
    exact ⟨t*r, mul_nonneg ht.le hr,
      (mul_lt_mul_of_pos_left hr1 ht).trans_eq (mul_one t),
      (hs r θ) ▸ hv⟩
  · rintro ⟨s, hs0, hst, hv⟩
    have he : t * (s/t) = s := by field_simp
    refine ⟨s/t, div_nonneg hs0 ht.le, (div_lt_one ht).2 hst, ?_⟩
    rw [hs, he]
    exact hv

/-- Finite-disk estimates at the chosen truncation radii imply the
full open-disk Hall bad-set bound with exactly the same constant. -/
theorem full_disk_bad_le (μ : Measure ℝ) (g : ℂ → ℂ) (a : ℝ)
    {t : ℕ → ℝ} (hm : Monotone t) (ht : ∀ n, 0 < t n ∧ t n ≤ 1)
    (hc : Tendsto t atTop (𝓝 1)) {K : ℝ≥0∞}
    (hK : ∀ n, μ (badBelow (radialModulus
      (fun z => g (((t n : ℝ) : ℂ) * z))) a 1) ≤ K) :
    μ (badBelow (radialModulus g) a 1) ≤ K := by
  apply measure_badBelow_le μ (radialModulus g) a hm (fun n => (ht n).2) hc
  intro n
  rw [← badBelow_rescale g a (ht n).1]
  exact hK n

/-- The angular budget surviving the full-ray bad event. This formulation
uses addition rather than ENNReal subtraction and works for any window G. -/
theorem good_measure_budget {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : Set X) (v : ℝ → X → ℝ) (a : ℝ) {K : ℝ≥0∞}
    (hK : μ (badBelow v a 1) ≤ K) :
    μ G ≤ μ (G \ badBelow v a 1) + K := by
  have hsub : G ⊆ (G \ badBelow v a 1) ∪ badBelow v a 1 := by
    intro θ hθ
    by_cases h : θ ∈ badBelow v a 1
    · exact Or.inr h
    · exact Or.inl ⟨hθ, h⟩
  calc
    μ G ≤ μ ((G \ badBelow v a 1) ∪ badBelow v a 1) := measure_mono hsub
    _ ≤ μ (G \ badBelow v a 1) + μ (badBelow v a 1) := measure_union_le _ _
    _ ≤ _ := add_le_add_right hK _

/-- If the prescribed angular window has more mass than the bad-set
budget, there is a direction satisfying the non-strict bound at every
radial time, including zeros handled by the original strict event. -/
theorem exists_good_ray {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : Set X) (v : ℝ → X → ℝ) (a : ℝ) {K : ℝ≥0∞}
    (hK : μ (badBelow v a 1) ≤ K) (hG : K < μ G) :
    ∃ θ ∈ G, ∀ r : ℝ, 0 ≤ r → r < 1 → a ≤ v r θ := by
  by_contra hn
  have hsub : G ⊆ badBelow v a 1 := by
    intro θ hθ
    by_contra hb
    apply hn
    refine ⟨θ, hθ, ?_⟩
    intro r hr hr1
    exact le_of_not_gt (fun hv => hb ⟨r, hr, hr1, hv⟩)
  exact (not_le_of_gt hG) ((measure_mono hsub).trans hK)

end Erdos514.HallTruncation
