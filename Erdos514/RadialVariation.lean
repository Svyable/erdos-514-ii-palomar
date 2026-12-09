module

public import Mathlib
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! The actual passage from an integrated radial speed budget to the
extended variation used by the exact Erdős 514(ii) statement.
No differentiability at the missing right endpoint is required. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Erdos514.ShortAscent

/-- A nondecreasing scalar length clock controls every finite partition
of a curve, hence its full variation. The clock is bounded on the
parameter set, which need not itself be closed. -/
theorem variation_le_of_increment_bound {p : ℝ → ℂ} {s : Set ℝ}
    {A : ℝ → ℝ} {L : ℝ}
    (hm : MonotoneOn A s) (h0 : ∀ t ∈ s, 0 ≤ A t)
    (hL : ∀ t ∈ s, A t ≤ L)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → dist (p y) (p x) ≤ A y-A x) :
    eVariationOn p s ≤ ENNReal.ofReal L := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,u,hu,hus⟩
  have hsum : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, edist (p (u (i+1))) (p (u i))) ≤
        ENNReal.ofReal (A (u k)-A (u 0)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : A (u k) ≤ A (u (k+1)) :=
        hm (hus k) (hus (k+1)) (hu (Nat.le_succ k))
      have hbase : A (u 0) ≤ A (u k) :=
        hm (hus 0) (hus k) (hu (Nat.zero_le k))
      have hed : edist (p (u (k+1))) (p (u k)) ≤
          ENNReal.ofReal (A (u (k+1))-A (u k)) := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hd _ (hus _) _ (hus _) (hu (Nat.le_succ k)))
      rw [Finset.sum_range_succ]
      calc
        _ ≤ ENNReal.ofReal (A (u k)-A (u 0)) +
            ENNReal.ofReal (A (u (k+1))-A (u k)) := add_le_add ih hed
        _ = _ := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hbase) (sub_nonneg.mpr hstep)]
          congr 1
          ring
  exact (hsum n).trans (ENNReal.ofReal_le_ofReal (by
    linarith [hL (u n) (hus n), h0 (u 0) (hus 0)]))

/-- The complete half-open interval variation is controlled by an
integrable nonnegative speed majorant, including repeated visits
and arbitrary finite partitions, not just endpoint displacement. -/
theorem variation_le_lintegral_speed {p : ℝ → ℂ} {B : ℝ → ℝ}
    {a b : ℝ} (hc : ContinuousOn p (Ico a b))
    (hB : IntegrableOn B (Ico a b)) (hn : ∀ t, 0 ≤ B t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt p (deriv p t) t)
    (hbound : ∀ t ∈ Ioo a b, ‖deriv p t‖ ≤ B t) :
    eVariationOn p (Ico a b) ≤ ∫⁻ t in Ico a b, ENNReal.ofReal (B t) := by
  let A : ℝ → ℝ := fun t => ∫ x in a..t, B x
  let L : ℝ := ∫ x in Ico a b, B x
  have hint (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y < b) :
      IntervalIntegrable B volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
      (hB.mono_set (fun z hz => ⟨hx.trans hz.1.le,hz.2.trans_lt hy⟩))
  have hdiff (x y : ℝ) (hx : x ∈ Ico a b) (hy : y ∈ Ico a b) (hxy : x ≤ y) :
      A y-A x = ∫ t in x..y, B t := by
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hint a x le_rfl hx.1 hx.2) (hint x y hx.1 hxy hy.2)
    dsimp [A]
    linarith
  have hm : MonotoneOn A (Ico a b) := by
    intro x hx y hy hxy
    have h : 0 ≤ ∫ t in x..y, B t :=
      intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy hn
    rw [← hdiff x y hx hy hxy] at h
    linarith
  have h0 (t : ℝ) (ht : t ∈ Ico a b) : 0 ≤ A t :=
    intervalIntegral.integral_nonneg_of_forall ht.1 hn
  have hL (t : ℝ) (ht : t ∈ Ico a b) : A t ≤ L := by
    have hsub : Ioc a t ⊆ Ico a b :=
      fun z hz => ⟨hz.1.le,hz.2.trans_lt ht.2⟩
    have hi := hB.mono_set hsub
    have hle : (∫⁻ x in Ioc a t, ENNReal.ofReal (B x)) ≤
        ∫⁻ x in Ico a b, ENNReal.ofReal (B x) := lintegral_mono_set hsub
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
      ← ofReal_integral_eq_lintegral_ofReal hB (ae_of_all _ hn),
      ← intervalIntegral.integral_of_le ht.1] at hle
    have hLn : 0 ≤ L := integral_nonneg_of_ae (ae_of_all _ hn)
    exact (ENNReal.ofReal_le_ofReal_iff hLn).mp hle
  have hdist (x : ℝ) (hx : x ∈ Ico a b) (y : ℝ) (hy : y ∈ Ico a b)
      (hxy : x ≤ y) : dist (p y) (p x) ≤ A y-A x := by
    rw [hdiff x y hx hy hxy,dist_eq_norm]
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hxy
      (hc.mono (fun z hz => ⟨hx.1.trans hz.1,hz.2.trans_lt hy.2⟩))
    · intro t ht
      exact (hd t ⟨hx.1.trans_lt ht.1,ht.2.trans hy.2⟩).differentiableAt.differentiableWithinAt
    · exact ae_of_all _ (fun t ht => hbound t ⟨hx.1.trans_lt ht.1,ht.2.trans hy.2⟩)
    · exact hint x y hx.1 hxy hy.2
  calc
    _ ≤ ENNReal.ofReal L := variation_le_of_increment_bound hm h0 hL hdist
    _ = _ := ofReal_integral_eq_lintegral_ofReal hB (ae_of_all _ hn)

/-- A finite integrated speed budget implies bounded variation on the
half-open interval; the endpoint extension can then use Mathlib's
one-sided limit theorem. -/
theorem boundedVariation_of_speed {p : ℝ → ℂ} {B : ℝ → ℝ}
    {a b : ℝ} (hc : ContinuousOn p (Ico a b))
    (hB : IntegrableOn B (Ico a b)) (hn : ∀ t, 0 ≤ B t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt p (deriv p t) t)
    (hbound : ∀ t ∈ Ioo a b, ‖deriv p t‖ ≤ B t) :
    BoundedVariationOn p (Ico a b) := by
  have h := variation_le_lintegral_speed hc hB hn hd hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hB (ae_of_all _ hn)] at h
  exact (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne

end Erdos514.ShortAscent
