module

public import Erdos514.ArcTimeRadius

/-! Gluing finite ascent stages using the actual Problem 1115 variation
definition. Local unit-speed variation is preserved across finitely many
stage boundaries; a diverging clock rules out a finite accumulation time. -/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Erdos514.ArcTime

/-- Every nonnegative time is in a stage. The first upper endpoint not
below t determines a valid stage, including at an exact boundary. -/
theorem clock_covers {S : ℕ → ℝ} (h0 : S 0 = 0)
    (hS : Tendsto S atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, t ∈ Icc (S n) (S (n+1)) := by
  classical
  have hex : ∃ n : ℕ, t ≤ S (n+1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hS.eventually_ge_atTop t)
    exact ⟨N, hN (N+1) (Nat.le_succ N)⟩
  let n := Nat.find hex
  have hupper : t ≤ S (n+1) := Nat.find_spec hex
  refine ⟨n, ?_, hupper⟩
  have hmin : ∀ m : ℕ, t ≤ S (m+1) → n ≤ m :=
    fun m hm => Nat.find_min' hex hm
  cases hn : n with
  | zero => simpa [hn, h0] using ht
  | succ m =>
    by_contra h
    have hm : t ≤ S (m+1) := by simpa [hn] using (lt_of_not_ge h).le
    have hle := hmin m hm
    omega

/-- Additivity of variation on adjacent closed intervals, specialized
from the pinned Mathlib theorem with ambient set univ. -/
theorem variation_adjacent (γ : ℝ → ℂ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn γ (Icc a b) + eVariationOn γ (Icc b c) =
      eVariationOn γ (Icc a c) := by
  simpa only [Set.univ_inter] using
    (eVariationOn.Icc_add_Icc γ (s := Set.univ) hab hbc (Set.mem_univ b))

/-- Local arc-length identities on every stage imply the exact global
arc-length identity, including intervals crossing arbitrarily many
stage boundaries. No assumption of injectivity is necessary. -/
theorem arclength_of_stages {γ : ℝ → ℂ} {S : ℕ → ℝ}
    (h0 : S 0 = 0) (hS : Tendsto S atTop atTop)
    (hlocal : ∀ n : ℕ, ∀ a b : ℝ, S n ≤ a → a ≤ b → b ≤ S (n+1) →
      eVariationOn γ (Icc a b) = ENNReal.ofReal (b-a)) :
    PathLength.IsArcLengthParam γ := by
  have hprefix : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ S (n+1) →
      eVariationOn γ (Icc a b) = ENNReal.ofReal (b-a) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hb
      exact hlocal 0 a b (by simpa only [h0] using ha) hab hb
    | succ n ih =>
      intro a b ha hab hb
      by_cases hprev : b ≤ S (n+1)
      · exact ih a b ha hab hprev
      by_cases hnext : S (n+1) ≤ a
      · exact hlocal (n+1) a b hnext hab hb
      have ha' : a ≤ S (n+1) := le_of_lt (lt_of_not_ge hnext)
      have hb' : S (n+1) ≤ b := le_of_lt (lt_of_not_ge hprev)
      rw [← variation_adjacent γ ha' hb', ih a (S (n+1)) ha ha' le_rfl,
        hlocal (n+1) (S (n+1)) b le_rfl hb' hb,
        ← ENNReal.ofReal_add (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
      congr 1
      ring
  intro a b ha hab
  obtain ⟨n, hn⟩ := clock_covers h0 hS (ha.trans hab)
  exact hprefix n a b ha hab hn.2

/-- Stage compatibility at the shared endpoint implies compatibility
on any overlapping closed stage intervals. Strict increase of the clock
makes nonadjacent overlaps impossible. -/
theorem stages_agree {S : ℕ → ℝ} (hS : StrictMono S)
    {σ : ℕ → ℝ → ℂ}
    (hjoin : ∀ n, σ n (S (n+1)) = σ (n+1) (S (n+1)))
    {i j : ℕ} {t : ℝ} (hi : t ∈ Icc (S i) (S (i+1)))
    (hj : t ∈ Icc (S j) (S (j+1))) : σ i t = σ j t := by
  have hforward : ∀ p q : ℕ, p < q →
      t ∈ Icc (S p) (S (p+1)) → t ∈ Icc (S q) (S (q+1)) →
      σ p t = σ q t := by
    intro p q hpq hp hq
    have hpq' : p+1 ≤ q := by omega
    have hle := hS.monotone hpq'
    have heq : S (p+1) = S q := le_antisymm hle (hq.1.trans hp.2)
    have hindex : p+1 = q := hS.injective heq
    have ht : t = S (p+1) := le_antisymm hp.2 (hle.trans hq.1)
    rw [ht, ← hindex]
    exact hjoin p
  rcases lt_trichotomy i j with h | h | h
  · exact hforward i j h hi hj
  · subst j; rfl
  · exact (hforward j i h hj hi).symm

/-- Select a single real path from compatible absolute-time stages,
and extend it constantly to negative times. At an exact boundary
the choice of stage is immaterial. -/
theorem exists_stage_gluing {S : ℕ → ℝ} (h0 : S 0 = 0)
    (hmono : StrictMono S) (hS : Tendsto S atTop atTop)
    (σ : ℕ → ℝ → ℂ)
    (hjoin : ∀ n, σ n (S (n+1)) = σ (n+1) (S (n+1))) :
    ∃ γ : ℝ → ℂ, (∀ t ≤ 0, γ t = σ 0 0) ∧
      ∀ n, Set.EqOn γ (σ n) (Icc (S n) (S (n+1))) := by
  classical
  let γ : ℝ → ℂ := fun t =>
    if ht : 0 ≤ t then σ (Classical.choose (clock_covers h0 hS ht)) t
    else σ 0 0
  have hmatch (n : ℕ) (t : ℝ) (ht : t ∈ Icc (S n) (S (n+1))) :
      γ t = σ n t := by
    have hnonneg : 0 ≤ t := by
      have hle : S 0 ≤ S n := hmono.monotone (Nat.zero_le n)
      rw [h0] at hle
      exact hle.trans ht.1
    unfold γ
    rw [dif_pos hnonneg]
    exact stages_agree hmono hjoin
      (Classical.choose_spec (clock_covers h0 hS hnonneg)) ht
  refine ⟨γ, ?_, fun n t ht => hmatch n t ht⟩
  intro t ht
  rcases lt_or_eq_of_le ht with h | rfl
  · simp [γ, not_le_of_gt h]
  · apply hmatch 0 0
    exact ⟨by rw [h0], by simpa only [h0] using hmono.monotone (Nat.zero_le 1)⟩

/-- The clock bound and a lower value bound within each stage imply
pointwise time-power growth on the single glued path. -/
theorem time_power_of_stages {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {S s : ℕ → ℝ} {α : ℝ} (h0 : S 0 = 0)
    (hmono : Monotone S) (hS : Tendsto S atTop atTop)
    (hpos : ∀ n, 0 ≤ s n) (hα : 0 < α)
    (hclock : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      S (n+1) ≤ Real.exp (η * s n))
    (hvalue : ∀ n t, t ∈ Icc (S n) (S (n+1)) →
      Real.exp (α * s n) ≤ ‖f (γ t)‖) :
    PathLength.TimePowerGrowth f γ := by
  intro k
  let η := α / ((k : ℝ)+1)
  have hden : 0 < (k : ℝ)+1 := by positivity
  have hη : 0 < η := div_pos hα hden
  have hmul : (k : ℝ)*η ≤ α := by
    calc
      (k : ℝ)*η ≤ ((k : ℝ)+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = η*((k : ℝ)+1) := mul_comm _ _
      _ = α := div_mul_cancel₀ α hden.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hclock η hη)
  filter_upwards [eventually_ge_atTop (max 0 (S N + 1))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  obtain ⟨n, hn⟩ := clock_covers h0 hS ht0
  have hnN : N ≤ n := by
    by_contra hh
    have hle : n+1 ≤ N := by omega
    have htn : t ≤ S N := hn.2.trans (hmono hle)
    linarith [(le_max_right 0 (S N+1)).trans ht]
  calc
    t ^ k ≤ (Real.exp (η * s n)) ^ k :=
      pow_le_pow_left₀ ht0 (hn.2.trans (hN n hnN)) k
    _ = Real.exp ((k : ℝ) * (η * s n)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (α * s n) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmul (hpos n)
    _ ≤ ‖f (γ t)‖ := hvalue n t hn

/-- The global arc-length identity and constant negative-time extension
imply continuity; no separate infinite-pasting topology argument is needed. -/
theorem lipschitz_of_arclength_constant {γ : ℝ → ℂ}
    (hp : PathLength.IsArcLengthParam γ) (hc : ∀ t ≤ 0, γ t = γ 0) :
    LipschitzWith 1 γ := by
  apply LipschitzWith.mk_one
  have hordered : ∀ a b : ℝ, a ≤ b → dist (γ a) (γ b) ≤ dist a b := by
    intro a b hab
    have hdist : dist a b = b-a := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    rw [hdist]
    by_cases ha : 0 ≤ a
    · exact PathLength.dist_le_duration hp ha hab
    by_cases hb : b ≤ 0
    · rw [hc a (le_of_not_ge ha), hc b hb, dist_self]
      exact sub_nonneg.mpr hab
    · rw [hc a (le_of_not_ge ha)]
      have h := PathLength.dist_le_duration hp (a := 0) (b := b)
        le_rfl (le_of_not_ge hb)
      linarith
  intro a b
  rcases le_total a b with hab | hba
  · exact hordered a b hab
  · rw [dist_comm (γ a) (γ b), dist_comm a b]
    exact hordered b a hba

/-- The complete assembly theorem from absolute-time local ascent stages.
The remaining inputs are their existence and quantitative duration bounds;
the conclusion is the single continuous unit-speed time-power escape
certificate used by the unconditional part-(ii) reduction. -/
theorem assemble_time_power {f : ℂ → ℂ} {S s : ℕ → ℝ} {α : ℝ}
    (h0 : S 0 = 0) (hmono : StrictMono S) (hS : Tendsto S atTop atTop)
    (hpos : ∀ n, 0 ≤ s n) (hα : 0 < α)
    (hclock : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      S (n+1) ≤ Real.exp (η * s n))
    (σ : ℕ → ℝ → ℂ)
    (hjoin : ∀ n, σ n (S (n+1)) = σ (n+1) (S (n+1)))
    (hlocal : ∀ n : ℕ, ∀ a b : ℝ, S n ≤ a → a ≤ b → b ≤ S (n+1) →
      eVariationOn (σ n) (Icc a b) = ENNReal.ofReal (b-a))
    (hvalue : ∀ n t, t ∈ Icc (S n) (S (n+1)) →
      Real.exp (α*s n) ≤ ‖f (σ n t)‖) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ PathLength.IsArcLengthParam γ ∧
      PathLength.TimePowerGrowth f γ := by
  obtain ⟨γ, hc, hm⟩ := exists_stage_gluing h0 hmono hS σ hjoin
  have hp : PathLength.IsArcLengthParam γ := by
    apply arclength_of_stages h0 hS
    intro n a b ha hab hb
    have heq : Set.EqOn γ (σ n) (Icc a b) :=
      fun t ht => hm n (show t ∈ Icc (S n) (S (n+1)) from
        ⟨ha.trans ht.1, ht.2.trans hb⟩)
    exact (eVariationOn.congr heq).trans (hlocal n a b ha hab hb)
  have hconstant : ∀ t ≤ 0, γ t = γ 0 :=
    fun t ht => (hc t ht).trans (hc 0 le_rfl).symm
  refine ⟨γ, (lipschitz_of_arclength_constant hp hconstant).continuous, hp, ?_⟩
  apply time_power_of_stages h0 hmono.monotone hS hpos hα hclock
  intro n t ht
  rw [hm n ht]
  exact hvalue n t ht

end Erdos514.ArcTime
