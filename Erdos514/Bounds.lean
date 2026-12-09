module

public import Erdos514.Foundations
public import Erdos514.PathBarrier

/-! Quantitative estimates for the explicit alternating exponential series. -/

@[expose] public section

open Filter Set Finset
open scoped BigOperators Topology

namespace Erdos514.DirectConstruction

theorem le_maxModulus_counterexample {z : ℂ} {r : ℝ} (hz : ‖z‖ = r) :
    ‖counterexample z‖ ≤ maxModulus counterexample r := by
  unfold maxModulus
  have hb : BddAbove (Set.range (fun w : {w : ℂ // ‖w‖ = r} => ‖counterexample w‖)) := by
    refine ⟨∑' i, majorant r i, ?_⟩
    rintro _ ⟨w, rfl⟩
    unfold counterexample
    exact tsum_of_norm_bounded (summable_majorant r).hasSum
      (norm_term_le_majorant w.property.le)
  exact le_ciSup hb ⟨z, hz⟩

theorem term_real_re (n : ℕ) (x : ℝ) :
    (term n (x : ℂ)).re = ‖term n (x : ℂ)‖ := by
  by_cases h : n % 2 = 0 <;>
    norm_num [term, sign, h, Complex.exp_re, Complex.norm_exp,
      Complex.mul_im, Complex.div_im]

/-- Positive summands on the real line rule out cancellation. -/
theorem norm_term_le_counterexample_real (n : ℕ) (x : ℝ) :
    ‖term n (x : ℂ)‖ ≤ ‖counterexample (x : ℂ)‖ := by
  have hs : Summable (fun i => (term i (x : ℂ)).re) := by
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.summable (summable_terms (x : ℂ))
  have heq : (counterexample (x : ℂ)).re = ∑' i, (term i (x : ℂ)).re := by
    unfold counterexample
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.map_tsum (summable_terms (x : ℂ))
  calc
    ‖term n (x : ℂ)‖ = (term n (x : ℂ)).re := (term_real_re n x).symm
    _ ≤ ∑' i, (term i (x : ℂ)).re :=
      hs.le_tsum n (fun i _ => by rw [term_real_re]; exact norm_nonneg _)
    _ = (counterexample (x : ℂ)).re := heq.symm
    _ ≤ ‖counterexample (x : ℂ)‖ := Complex.re_le_norm _

theorem real_growth (x : ℝ) :
    Real.exp (4 * (x - 3 / 2)) ≤ ‖counterexample (x : ℂ)‖ := by
  calc
    Real.exp (4 * (x - 3 / 2)) = ‖term 0 (x : ℂ)‖ := by
      rw [norm_term]
      norm_num [coefficient]
    _ ≤ _ := norm_term_le_counterexample_real 0 x

theorem maxModulus_tendsto : Tendsto (maxModulus counterexample) atTop atTop := by
  refine tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨max 2 (b + 2), ?_⟩)
  intro r hr
  have hr₂ : 2 ≤ r := (le_max_left _ _).trans hr
  have hrb : b + 2 ≤ r := (le_max_right _ _).trans hr
  have hr₀ : 0 ≤ r := by linarith
  calc
    b ≤ 4 * (r - 3 / 2) + 1 := by linarith
    _ ≤ Real.exp (4 * (r - 3 / 2)) := Real.add_one_le_exp _
    _ ≤ ‖counterexample (r : ℂ)‖ := real_growth r
    _ ≤ maxModulus counterexample r :=
      le_maxModulus_counterexample (by simp [Complex.norm_real, abs_of_nonneg hr₀])

noncomputable def radius (n : ℕ) : ℝ := (n : ℝ) + 2

noncomputable def peak (n : ℕ) : ℝ :=
  if n % 2 = 0 then radius n else -radius n

theorem norm_peak (n : ℕ) : ‖(peak n : ℂ)‖ = radius n := by
  have hr : 0 ≤ radius n := by unfold radius; positivity
  by_cases h : n % 2 = 0 <;>
    simp [peak, h, Complex.norm_real, abs_of_nonneg hr]

theorem peak_lower (n : ℕ) :
    Real.exp ((coefficient (n + 1) : ℝ) / 2) ≤
      maxModulus counterexample (radius n) := by
  calc
    Real.exp ((coefficient (n + 1) : ℝ) / 2) = ‖term n (peak n : ℂ)‖ := by
      rw [norm_term]
      by_cases h : n % 2 = 0 <;>
        simp [peak, radius, h] <;> ring_nf
    _ ≤ ‖counterexample (peak n : ℂ)‖ := norm_term_le_counterexample_real n (peak n)
    _ ≤ _ := le_maxModulus_counterexample (norm_peak n)

noncomputable def prefixBound (n : ℕ) : ℝ :=
  Real.exp ((coefficient n : ℝ) * radius n)

noncomputable def tailBound : ℝ := ∑' i : ℕ, Real.exp (-(i : ℝ))

theorem prefixBound_one (n : ℕ) : 1 ≤ prefixBound n := by
  unfold prefixBound radius
  exact Real.one_le_exp (by positivity)

theorem tailBound_nonneg : 0 ≤ tailBound := by
  unfold tailBound
  exact tsum_nonneg (fun _ => by positivity)

/-- Opposite semicircle condition, with zero-based parity. -/
def OnBarrier (n : ℕ) (z : ℂ) : Prop :=
  ‖z‖ = radius n ∧ (if n % 2 = 0 then z.re ≤ 0 else 0 ≤ z.re)

theorem prefix_term_bound {n i : ℕ} {z : ℂ} (hz : OnBarrier n z)
    (hi : i ≤ n) : ‖term i z‖ ≤ prefixBound n := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · apply (norm_term_le_majorant hz.1.le i).trans
    rw [majorant, prefixBound, Real.exp_le_exp]
    have hc : (coefficient (i + 1) : ℝ) ≤ (coefficient n : ℝ) := by
      exact_mod_cast coefficient_monotone (show i + 1 ≤ n by omega)
    calc
      (coefficient (i + 1) : ℝ) * (radius n - ((i : ℝ) + 3 / 2))
          ≤ (coefficient (i + 1) : ℝ) * radius n :=
            mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ i by positivity])
              (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by unfold radius; positivity)
  · subst i
    apply le_trans _ (prefixBound_one n)
    rw [norm_term, ← Real.exp_zero, Real.exp_le_exp]
    have hs := hz.2
    by_cases h : n % 2 = 0 <;> simp [h] at hs ⊢ <;>
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [show (0 : ℝ) ≤ n by positivity])

theorem tail_series_bound {n : ℕ} {z : ℂ} (hz : ‖z‖ = radius n) :
    ‖∑' i : ℕ, term (i + (n + 1)) z‖ ≤ tailBound := by
  unfold tailBound
  apply tsum_of_norm_bounded Real.summable_exp_neg_nat.hasSum
  intro i
  apply (norm_term_le_majorant hz.le (i + (n + 1))).trans
  have hR : radius n ≤ ((i + (n + 1) : ℕ) : ℝ) + 1 := by
    unfold radius
    push_cast
    linarith [show (0 : ℝ) ≤ i by positivity]
  apply (majorant_tail hR).trans
  rw [Real.exp_le_exp]
  push_cast
  linarith [show (0 : ℝ) ≤ n by positivity]

theorem barrier_upper {n : ℕ} {z : ℂ} (hz : OnBarrier n z) :
    ‖counterexample z‖ ≤ ((n : ℝ) + 1) * prefixBound n + tailBound := by
  have hprefix : ‖∑ i ∈ range (n + 1), term i z‖ ≤ ((n : ℝ) + 1) * prefixBound n := by
    calc
      ‖∑ i ∈ range (n + 1), term i z‖ ≤ ∑ i ∈ range (n + 1), ‖term i z‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ range (n + 1), prefixBound n :=
        Finset.sum_le_sum (fun i hi => prefix_term_bound hz (by
          have := Finset.mem_range.mp hi
          omega))
      _ = _ := by simp [nsmul_eq_mul]
  unfold counterexample
  rw [← (summable_terms z).sum_add_tsum_nat_add (n + 1)]
  exact (norm_add_le _ _).trans (add_le_add hprefix (tail_series_bound hz.1))

/-- The denominator is large enough to dominate the entire finite prefix and tail. -/
theorem barrier_small {n : ℕ} {z : ℂ} (hz : OnBarrier n z)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (he : 1 ≤ ε * ((n : ℝ) + 1))
    (hh : (n : ℝ) + 1 + tailBound <
      η * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2))) :
    ‖counterexample z‖ / maxModulus counterexample ‖z‖ ^ ε < η := by
  rw [hz.1]
  have hP : 0 < prefixBound n := by unfold prefixBound; positivity
  have hM : 0 < maxModulus counterexample (radius n) :=
    (Real.exp_pos _).trans_le (peak_lower n)
  have hc : (coefficient (n + 1) : ℝ) =
      2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((coefficient n : ℝ) + ((n : ℝ) + 1)) := by
    rw [coefficient]
    push_cast
    ring
  have hExp : (coefficient n : ℝ) * radius n + ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
      (coefficient (n + 1) : ℝ) / 2 * ε := by
    rw [hc]
    unfold radius
    calc
      _ = (((n : ℝ) + 2) * ((coefficient n : ℝ) + ((n : ℝ) + 1))) * 1 := by ring
      _ ≤ (((n : ℝ) + 2) * ((coefficient n : ℝ) + ((n : ℝ) + 1))) *
          (ε * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have haux : 1 + ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ Real.exp (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    simpa only [add_comm] using (Real.add_one_le_exp (((n : ℝ) + 1) * ((n : ℝ) + 2)))
  have hD : prefixBound n * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
      maxModulus counterexample (radius n) ^ ε := by
    calc
      _ ≤ prefixBound n * Real.exp (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left haux hP.le
      _ = Real.exp ((coefficient n : ℝ) * radius n +
          ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by rw [prefixBound, Real.exp_add]
      _ ≤ Real.exp ((coefficient (n + 1) : ℝ) / 2 * ε) :=
        Real.exp_le_exp.mpr hExp
      _ = Real.exp ((coefficient (n + 1) : ℝ) / 2) ^ ε := Real.exp_mul _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le (peak_lower n) hε.le
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hM ε)).2
  calc
    ‖counterexample z‖ ≤ ((n : ℝ) + 1) * prefixBound n + tailBound :=
      barrier_upper hz
    _ ≤ ((n : ℝ) + 1 + tailBound) * prefixBound n := by
      have ht := mul_nonneg tailBound_nonneg (sub_nonneg.mpr (prefixBound_one n))
      nlinarith
    _ < (η * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2))) * prefixBound n :=
      mul_lt_mul_of_pos_right hh hP
    _ = η * (prefixBound n * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hη.le

end Erdos514.DirectConstruction
