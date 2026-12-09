module

public import Erdos514.ArcTimeStages

/-! Finite arclength reparametrization via the accumulated-variation clock.
The surjective monotone clock may have plateaux; the original path is
constant on each fibre. No strict monotonicity of the original path is
assumed. -/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Erdos514.ArcTime

noncomputable def variationClock (p : ℝ → ℂ) (t : ℝ) : ℝ :=
  (eVariationOn p (Icc 0 t)).toReal

theorem variationClock_zero (p : ℝ → ℂ) : variationClock p 0 = 0 := by
  unfold variationClock
  rw [eVariationOn.subsingleton p (by simp)]
  simp

theorem variationClock_add {p : ℝ → ℂ}
    (hfin : BoundedVariationOn p (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    variationClock p b = variationClock p a +
      (eVariationOn p (Icc a b)).toReal := by
  have hfa : eVariationOn p (Icc 0 a) ≠ ⊤ :=
    hfin.mono (Icc_subset_Icc le_rfl (hab.trans hb))
  have hfab : eVariationOn p (Icc a b) ≠ ⊤ :=
    hfin.mono (Icc_subset_Icc ha hb)
  unfold variationClock
  rw [← variation_adjacent p ha hab, ENNReal.toReal_add hfa hfab]

theorem variationClock_mono {p : ℝ → ℂ}
    (hfin : BoundedVariationOn p (Icc 0 1)) :
    MonotoneOn (variationClock p) (Icc 0 1) := by
  intro a ha b hb hab
  rw [variationClock_add hfin ha.1 hab hb.2]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Equal finite clock times imply equal positions, even across a
stationary stretch. -/
theorem variationClock_fibre {p : ℝ → ℂ}
    (hfin : BoundedVariationOn p (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (he : variationClock p a = variationClock p b) : p a = p b := by
  have hordered : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      x ≤ y → variationClock p x = variationClock p y → p x = p y := by
    intro x y hx hy hxy h
    have hfxy : eVariationOn p (Icc x y) ≠ ⊤ :=
      hfin.mono (Icc_subset_Icc hx.1 hy.2)
    have hadd := variationClock_add hfin hx.1 hxy hy.2
    have hz : (eVariationOn p (Icc x y)).toReal = 0 := by linarith
    have hzero : eVariationOn p (Icc x y) = 0 := by
      rw [← ENNReal.ofReal_toReal hfxy, hz, ENNReal.ofReal_zero]
    have hd := (eVariationOn.eq_zero_iff p).mp hzero x
      (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy)
    exact edist_eq_zero.mp hd
  rcases le_total a b with hab | hba
  · exact hordered a b ha hb hab he
  · exact (hordered b a hb ha hba he.symm).symm

/-- A continuous clock takes all intermediate values on any subinterval.
This is the only topological input to the clock inversion. -/
theorem continuous_clock_image {V : ℝ → ℝ}
    (hc : ContinuousOn V (Icc 0 1)) (hm : MonotoneOn V (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    V '' Icc a b = Icc (V a) (V b) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have ham : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hbm : b ∈ Icc a b := right_mem_Icc.mpr hab
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hm (hsub ham) (hsub hx) hx.1, hm (hsub hx) (hsub hbm) hx.2⟩
  · have hconn : IsPreconnected (V '' Icc a b) :=
      isPreconnected_Icc.image _ (hc.mono hsub)
    exact hconn.Icc_subset (Set.mem_image_of_mem V ham) (Set.mem_image_of_mem V hbm)

/-- Finite arclength reparametrization assuming continuity of the finite
variation clock. The next local lemma discharges this clock-continuity
premise for rectifiable continuous paths. The range and endpoints are
preserved, so any pointwise lower modulus bound is preserved. -/
theorem exists_arclength_reparam_of_clock {p : ℝ → ℂ}
    (hfin : BoundedVariationOn p (Icc 0 1))
    (hc : ContinuousOn (variationClock p) (Icc 0 1)) :
    ∃ q : ℝ → ℂ,
      q 0 = p 0 ∧ q (variationClock p 1) = p 1 ∧
      (∀ t ∈ Icc 0 (variationClock p 1), q t ∈ p '' Icc 0 1) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ variationClock p 1 →
        eVariationOn q (Icc a b) = ENNReal.ofReal (b-a) := by
  classical
  let V := variationClock p
  let L := V 1
  have hV0 : V 0 = 0 := variationClock_zero p
  have hm : MonotoneOn V (Icc 0 1) := variationClock_mono hfin
  have him : V '' Icc 0 1 = Icc 0 L := by
    have h := continuous_clock_image hc hm (a := 0) (b := 1) le_rfl zero_le_one le_rfl
    change V '' Icc 0 1 = Icc (V 0) L at h
    simpa only [hV0] using h
  have hpre (t : ℝ) (ht : t ∈ Icc 0 L) :
      ∃ x ∈ Icc (0 : ℝ) 1, V x = t := by
    rw [← him] at ht
    exact ht
  let q : ℝ → ℂ := fun t =>
    if ht : t ∈ Icc 0 L then p (Classical.choose (hpre t ht)) else p 0
  have hfactor (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : q (V x) = p x := by
    have ht : V x ∈ Icc 0 L := by rw [← him]; exact Set.mem_image_of_mem V hx
    unfold q
    rw [dif_pos ht]
    have hspec := Classical.choose_spec (hpre (V x) ht)
    exact variationClock_fibre hfin hspec.1 hx hspec.2
  refine ⟨q, ?_, hfactor 1 (by norm_num), ?_, ?_⟩
  · simpa only [hV0] using hfactor 0 (by norm_num)
  · intro t ht
    unfold q
    rw [dif_pos ht]
    exact Set.mem_image_of_mem p (Classical.choose_spec (hpre t ht)).1
  · intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hab'
    · rw [eVariationOn.subsingleton q (by simp), sub_self, ENNReal.ofReal_zero]
    have ham : a ∈ Icc 0 L := ⟨ha, hab.trans hb⟩
    have hbm : b ∈ Icc 0 L := ⟨ha.trans hab, hb⟩
    obtain ⟨x, hx, hxa⟩ := hpre a ham
    obtain ⟨y, hy, hyb⟩ := hpre b hbm
    have hxy : x ≤ y := by
      by_contra hh
      have h := hm hy hx (le_of_not_ge hh)
      rw [hxa, hyb] at h
      exact (not_le_of_gt hab') h
    have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 hy.2
    have himxy : V '' Icc x y = Icc a b := by
      have h := continuous_clock_image hc hm hx.1 hxy hy.2
      change V '' Icc x y = Icc (V x) (V y) at h
      rw [h, hxa, hyb]
    have heq : Set.EqOn (q ∘ V) p (Icc x y) :=
      fun z hz => hfactor z (hsub hz)
    have hchange := eVariationOn.comp_eq_of_monotoneOn q V (hm.mono hsub)
    have hvar : eVariationOn q (Icc a b) = eVariationOn p (Icc x y) := by
      rw [← himxy, ← hchange]
      exact eVariationOn.congr heq
    have hadd := variationClock_add hfin hx.1 hxy hy.2
    change V y = V x + _ at hadd
    rw [hxa, hyb] at hadd
    have hreal : (eVariationOn p (Icc x y)).toReal = b-a := by linarith
    have hfxy : eVariationOn p (Icc x y) ≠ ⊤ := hfin.mono hsub
    rw [hvar, ← hreal, ENNReal.ofReal_toReal hfxy]

/-- The accumulated clock of a continuous rectifiable arc is continuous.
Mathlib's one-sided short-interval variation estimates eliminate the need
for a Lipschitz or differentiability assumption on the original arc. -/
theorem variationClock_continuous {p : ℝ → ℂ}
    (hfin : BoundedVariationOn p (Icc 0 1))
    (hp : ContinuousOn p (Icc 0 1)) :
    ContinuousOn (variationClock p) (Icc 0 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hl := hfin.tendsto_eVariationOn_Icc_zero_left
    ((hp x hx).mono (show Icc (0 : ℝ) 1 ∩ Iic x ⊆ Icc 0 1 from inter_subset_left))
  have hr := hfin.tendsto_eVariationOn_Icc_zero_right
    ((hp x hx).mono (show Icc (0 : ℝ) 1 ∩ Ici x ⊆ Icc 0 1 from inter_subset_left))
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hl).2 _ hε',
    (tendsto_order.1 hr).2 _ hε'] with y hy hleft hright
  have hy' : y ∈ Icc (0 : ℝ) 1 := hy
  rcases le_total y x with hyx | hxy
  · have hsub : Icc y x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hy'.1 hx.2
    rw [inter_eq_right.mpr hsub] at hleft
    have hvfin : eVariationOn p (Icc y x) ≠ ⊤ := hfin.mono hsub
    have hsmall := (ENNReal.toReal_lt_toReal hvfin ENNReal.ofReal_ne_top).2 hleft
    rw [ENNReal.toReal_ofReal hε.le] at hsmall
    have hadd := variationClock_add hfin hy'.1 hyx hx.2
    have hnonneg : 0 ≤ (eVariationOn p (Icc y x)).toReal := ENNReal.toReal_nonneg
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  · have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 hy'.2
    rw [inter_eq_right.mpr hsub] at hright
    have hvfin : eVariationOn p (Icc x y) ≠ ⊤ := hfin.mono hsub
    have hsmall := (ENNReal.toReal_lt_toReal hvfin ENNReal.ofReal_ne_top).2 hright
    rw [ENNReal.toReal_ofReal hε.le] at hsmall
    have hadd := variationClock_add hfin hx.1 hxy hy'.2
    have hnonneg : 0 ≤ (eVariationOn p (Icc x y)).toReal := ENNReal.toReal_nonneg
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- Full finite rectifiable arc reparametrization, with no clock-continuity
hypothesis. This is a general theorem about paths, independent of the
unproved analytic short-ascent existence statement. -/
theorem exists_arclength_reparam {p : ℝ → ℂ}
    (hfin : BoundedVariationOn p (Icc 0 1))
    (hp : ContinuousOn p (Icc 0 1)) :
    ∃ q : ℝ → ℂ,
      q 0 = p 0 ∧ q (variationClock p 1) = p 1 ∧
      (∀ t ∈ Icc 0 (variationClock p 1), q t ∈ p '' Icc 0 1) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ variationClock p 1 →
        eVariationOn q (Icc a b) = ENNReal.ofReal (b-a) :=
  exists_arclength_reparam_of_clock hfin (variationClock_continuous hfin hp)

end Erdos514.ArcTime
