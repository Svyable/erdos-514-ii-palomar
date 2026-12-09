module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.MetricSpace.Basic
public import Erdos514.HallDeficit

/-! L1 good truncation radii, ported verbatim from research/HallL1L2L3.lean
on PR #42 (branch cook/hall-l1-l2-l3, head d3ba2be) so that library modules
can import it. Only the L1 part (lines 1-297) is copied. -/

/-!
# Hall L1 + L2 + L3 for Erdős 514(ii)

Research-only file. Nothing here is imported by `Solution.lean`,
`CardinalSolution.lean`, or `UpstreamSolution.lean`, and nothing here
changes the Comparator or Palomar metadata.

Contents (see `research/HallFormalizationPlan.md`):

* L1: truncation radii with no boundary zero — bad radii are countable
  (isolated zeros + compact exhaustion), and a strictly monotone
  sequence of good radii tending to 1 exists. Note the plan states L1
  for `DifferentiableOn` `g`; discreteness of zeros genuinely needs
  analyticity, so the lemmas below take `AnalyticOnNhd` hypotheses.
  The zeros of the truncated function `gⱼ z = g (tⱼ * z)` in the
  closed disk are finite.
* L2: finite Blaschke factors have modulus 1 on the unit circle
  (single factor and finite products), and the norm transfer along a
  factorization `g = h * B`. The *existence* of the zero-free factor
  `h` is proved in `research/HallBlaschkeFactorization.lean`
  (`exists_blaschke_factorization`, via Mathlib's extended canonical
  decomposition; it needs a boundary-nonvanishing hypothesis, which
  the L1 good radii discharge).
* L4 assembly (`hall_assembly_good_radius`): at each L1 good radius
  the rescaled function admits the Blaschke factorization, the
  zero-free factor has the same modulus as the rescaled function on
  the unit circle, the logarithmic center identity holds for the
  Blaschke factor, and the canonical-side center budget
  (`exists_hall_center_budget`) holds too. The factorization itself
  is taken as a hypothesis (research files cannot import each other);
  it is exactly `exists_blaschke_factorization`, so the assembly
  applies to it directly once both files are in scope. The one
  identification not proved here is `‖h 0‖ = ‖h' 0‖` between the
  Blaschke factor and the canonical factor (it would transfer the
  `0 ≤ deficit` bound to the Blaschke side); see the lemma's doc
  comment.
* L3: the Poisson kernel on the unit circle and its polar form, plus
  the Poisson representation for a harmonic function on the closed
  disk (direct application of Mathlib's
  `HarmonicOnNhd.circleAverage_poissonKernel_smul`). Harmonicity of
  the specific candidate `H z = log (B / ‖h z‖)` for zero-free
  holomorphic `h` is also proved here, via Mathlib's
  `AnalyticAt.harmonicAt_log_norm` plus the constant `log B`.

This file is elaborated standalone (`lake env lean research/HallL1L2L3.lean`)
like the other `research/*.lean` files; it cannot import
`research/HallL5L0.lean`, so the few small helpers it needs
(`rayPoint`, `norm_rayPoint`, `dcirc`, the norm-square identities)
are duplicated here and marked as such.

No admitted gaps in this file.
-/

@[expose] public section

namespace Erdos514.Hall123

open Complex MeasureTheory Set Topology

/-! ## Shared helpers (duplicated from `HallL5L0.lean`) -/

/-- The point `r • exp(θi)` on the ray at angle `θ`. -/
noncomputable def rayPoint (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_rayPoint (r θ : ℝ) : ‖rayPoint r θ‖ = |r| := by
  have h : Complex.normSq (rayPoint r θ) = r ^ 2 := by
    simp only [rayPoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hcs := Real.sin_sq_add_cos_sq θ
    linear_combination (r ^ 2) * hcs
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r),
    ← Complex.normSq_eq_norm_sq, h, sq_abs]

/-- Circular distance between two angles, in `[0, π]`. -/
noncomputable def dcirc (θ φ : ℝ) : ℝ := Real.arccos (Real.cos (θ - φ))

theorem cos_dcirc (θ φ : ℝ) : Real.cos (dcirc θ φ) = Real.cos (θ - φ) :=
  Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-! ## L1: truncation radii with no boundary zero -/

/-- Bad radii: radii at which `g` vanishes somewhere on the circle. -/
def badRadii (g : ℂ → ℂ) : Set ℝ :=
  {r | r ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ θ, g (rayPoint r θ) = 0}

/-- Isolation of zeros: a non-identically-zero analytic function on
the disk does not vanish in a punctured neighborhood of any point of
the disk. The `≡ 0 near z₀` alternative is ruled out by the identity
theorem. -/
theorem analytic_isolated_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
  rcases (hg z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hev : g =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := h
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected
    have hEq : Set.EqOn g 0 (Metric.ball (0 : ℂ) 1) :=
      hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz₀ hev
    obtain ⟨w, hw, hwne⟩ := hne
    exact hwne (hEq hw)
  · exact h

/-- Zeros of a non-identically-zero analytic function in a closed
subdisk are finite (compact + discrete). -/
theorem finite_zeros_closedBall {g : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) :
    (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}).Finite := by
  have hcont : ContinuousOn g (Metric.ball (0 : ℂ) 1) := hg.continuousOn
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by linarith)
  have hclosed : IsClosed (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      isClosed_singleton
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) r) hclosed
      Set.inter_subset_left
  have hdisc : IsDiscrete (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
    rintro ⟨z₀, hz₀⟩
    have hz₀' : z₀ ∈ Metric.ball (0 : ℂ) 1 := hsub hz₀.1
    have h' : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → g z ≠ 0 := by
      have h := analytic_isolated_zero hg hne hz₀'
      simpa only [eventually_nhdsWithin_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff] using h
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp h'
    have hopen : IsOpen ((fun z : ↥(Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) =>
        (z : ℂ)) ⁻¹' Metric.ball z₀ δ) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    have hEq : (fun z : ↥(Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) =>
        (z : ℂ)) ⁻¹' Metric.ball z₀ δ = {⟨z₀, hz₀⟩} := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hzball
        by_contra hne'
        exact hδ hzball hne' (Set.mem_singleton_iff.mp hz.2)
      · intro hzz
        rw [hzz]
        exact Metric.mem_ball_self hδpos
    rwa [hEq] at hopen
  exact hcomp.finite hdisc

/-- The bad radii are countable: each bad radius is the norm of a zero
in some closed subdisk, and there are only finitely many zeros in
each closed subdisk. -/
theorem countable_badRadii {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) :
    (badRadii g).Countable := by
  have hsub : badRadii g ⊆ ⋃ n : ℕ,
      (fun z : ℂ => ‖z‖) ''
        (Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ∩ g ⁻¹' {0}) := by
    intro r hr
    obtain ⟨⟨hr0, hr1⟩, θ, hθ⟩ := hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    refine ⟨rayPoint r θ, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_rayPoint,
        abs_of_nonneg hr0.le]
      have h1r : (0 : ℝ) < 1 - r := by linarith
      have hN2 : (1 : ℝ) / (1 - r) < (N : ℝ) + 2 := by linarith
      have hdiv : (1 : ℝ) / ((N : ℝ) + 2) < 1 - r := by
        have h := one_div_lt_one_div_of_lt
          (show (0 : ℝ) < 1 / (1 - r) by positivity) hN2
        rwa [one_div_one_div] at h
      linarith
    · exact Set.mem_singleton_iff.mpr hθ
    · show ‖rayPoint r θ‖ = r
      rw [norm_rayPoint, abs_of_nonneg hr0.le]
  exact (Set.countable_iUnion fun n =>
    ((finite_zeros_closedBall (by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith) hg hne).image _).countable).mono hsub

/-- From a countable set of bad radii, a strictly monotone sequence
of good radii tending to 1 exists. Pure real analysis: the complement
of a countable set is dense. -/
theorem exists_good_radii_seq {S : Set ℝ} (hS : S.Countable) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ (∀ n, t n ∈ Set.Ioo 0 1) ∧ (∀ n, t n ∉ S) ∧
      Filter.Tendsto t Filter.atTop (𝓝 1) := by
  have hd : Dense Sᶜ := hS.dense_compl ℝ
  have key : ∀ a : ℝ, a < 1 → ∃ r, a < r ∧ r < 1 ∧ r ∉ S := by
    intro a ha
    have hne : (Set.Ioo a 1 ∩ Sᶜ).Nonempty :=
      hd.inter_open_nonempty (Set.Ioo a 1) isOpen_Ioo
        ⟨(a + 1) / 2, by constructor <;> linarith⟩
    obtain ⟨r, hr, hrS⟩ := hne
    exact ⟨r, hr.1, hr.2, hrS⟩
  choose u hu using key
  classical
  -- The sequence, packaged with the bound `< 1` in a subtype so the
  -- recursion is well-formed.
  let T : ℕ → {r : ℝ // r < 1} := fun n =>
    Nat.rec (motive := fun _ => {r : ℝ // r < 1})
      ⟨u 0 (by norm_num), (hu 0 (by norm_num)).2.1⟩
      (fun n ih =>
        ⟨u (max ih.1 (1 - 1 / ((n : ℝ) + 2))) (by
          apply max_lt_iff.mpr
          constructor
          · exact ih.2
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith),
        (hu _ _).2.1⟩) n
  have hT_zero : (T 0).1 = u 0 (by norm_num) := rfl
  have hT_succ : ∀ n, (T (n + 1)).1
      = u (max (T n).1 (1 - 1 / ((n : ℝ) + 2))) (by
          apply max_lt_iff.mpr
          constructor
          · exact (T n).2
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith) := fun _ => rfl
  have hTpos : ∀ n, 0 < (T n).1 := by
    intro n
    induction n with
    | zero => rw [hT_zero]; exact (hu 0 (by norm_num)).1
    | succ n ih =>
      rw [hT_succ]
      exact lt_trans ih (lt_of_le_of_lt (le_max_left _ _) (hu _ _).1)
  have hTnot : ∀ n, (T n).1 ∉ S := by
    intro n
    cases n with
    | zero => rw [hT_zero]; exact (hu 0 (by norm_num)).2.2
    | succ n => rw [hT_succ]; exact (hu _ _).2.2
  have hTmono : StrictMono (fun n => (T n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    show (T n).1 < (T (n + 1)).1
    rw [hT_succ]
    exact lt_of_le_of_lt (le_max_left _ _) (hu _ _).1
  have hTlow : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < (T n).1 := by
    intro n
    induction n with
    | zero =>
      rw [hT_zero]
      have h0 := (hu 0 (by norm_num)).1
      simpa using h0
    | succ n _ =>
      rw [hT_succ]
      push_cast
      have h2 : (1 : ℝ) - 1 / ((n : ℝ) + 1 + 1) = 1 - 1 / ((n : ℝ) + 2) := by
        ring_nf
      rw [h2]
      exact lt_of_le_of_lt (le_max_right _ _) (hu _ _).1
  have hlim : Filter.Tendsto (fun n => (T n).1) Filter.atTop (𝓝 1) := by
    have hlow : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1))
        Filter.atTop (𝓝 1) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (1 - 0)) :=
        Filter.Tendsto.const_sub 1 h0
      simpa using h1
    apply Filter.Tendsto.squeeze hlow tendsto_const_nhds
    · intro n
      exact (hTlow n).le
    · intro n
      exact (T n).2.le
  exact ⟨fun n => (T n).1, hTmono, fun n => ⟨hTpos n, (T n).2⟩, hTnot, hlim⟩

/-- L1 (main statement): for analytic `g` with `g 0 ≠ 0` there is a
strictly monotone sequence of good radii tending to 1, on whose
circles `g` never vanishes. -/
theorem exists_good_truncation_radii {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hg0 : g 0 ≠ 0) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ (∀ n, t n ∈ Set.Ioo 0 1) ∧
      (∀ n θ, g (rayPoint (t n) θ) ≠ 0) ∧ Filter.Tendsto t Filter.atTop (𝓝 1) := by
  have hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 :=
    ⟨0, Metric.mem_ball_self (by norm_num), hg0⟩
  obtain ⟨t, hmono, hIoo, hnot, hlim⟩ :=
    exists_good_radii_seq (countable_badRadii hg hne)
  refine ⟨t, hmono, hIoo, ?_, hlim⟩
  intro n θ hbad
  exact hnot n ⟨hIoo n, θ, hbad⟩

end Erdos514.Hall123
