module

public import EnvelopeForward
public import EnvelopeWindows
public import Erdos514.Transcendence

/-!
# Length envelopes for Erdős 514(ii): Theorem A and Theorem B

A formalization of Theorems A and B of `research/UniversalLengthEnvelopes.md` in
Svyable/erdos-514 (draft PR #104). It composes three ingredients:

* the registered length theorem `Erdos514.LengthPublication.length_variant`
  (PALOMAR-2026-12-11-000027, the Lewis–Rossi–Weitsman short-ascent route);
* the forward adapter `universalLittleO_of_power` in `EnvelopeForward.lean`;
* the window functions and the converse of Theorem A ported in `EnvelopeWindows.lean`.

Envelopes are arbitrary functions `H : ℝ → ℝ` positive on `(0, ∞)`, with no regularity.

**Theorem A** (`theoremA`). The following are equivalent:
1. `UniversalBigO H`: every transcendental entire `f` has an arc-length path `γ` and a constant
   `C` with total disk length `L_γ(r) ≤ C · H(M_f(r))` eventually (no escape or growth
   requirement on the path, so this is the weakest form);
2. `UniversalLittleO H`: the same with little-o, on one escaping superpolynomial
   unit-speed path;
3. `PowerLowerBound H`: `c · x^α ≤ H x` eventually for some `c, α > 0`;
4. `LogPowerLowerBound H`: `α · log x ≤ log (H x)` eventually for some `α > 0`, an explicit
   form of `liminf log H(x) / log x > 0` that avoids real-`liminf` junk values.

**Theorem B** (`theoremB`). The least size of a universal menu of weak envelopes (no
member satisfies 3) equals the dominating number, both for big-O menus on arbitrary arc-length
paths and for little-o menus on escaping superpolynomial paths. The upper bound uses the
step envelopes `stepEnvelope`; the lower bound builds one window function defeating every
member of a smaller menu.

**Theorem C** (`theoremC`), the dual of Theorem B. The least size of a family of transcendental
entire functions with no common positive weak envelope equals the bounding number `𝔟`, again
both for big-O and for little-o bounds. Below `𝔟`, the threshold sequences of the members
(`exists_stepThreshold`) have one eventual bound `D`, and `stepEnvelope D` serves them all. At
`𝔟`, the window functions (`not_bigOEnvelope_window`) of an unbounded family defeat every weak
envelope. In the language of Galois–Tukey connections, Theorems B and C say that the relation
"`H` is an envelope for `f`" between transcendental entire functions and weak envelopes has
the same norm and dual norm as eventual domination on `ℕ → ℕ`.

No novelty or priority is claimed; this formalizes arguments built on Lewis–Rossi–Weitsman
(1984) and the registered entry above.
-/

@[expose] public section

open Filter Set MeasureTheory Polynomial Bornology Asymptotics
open scoped ENNReal Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.LengthPublication

open Erdos514.EnvelopeWindows

/-! ### Definitions -/

/-- The envelope is positive on `(0, ∞)`. -/
def EnvelopePositive (H : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < H x

/-- Theorem A (1): a universal big-O length bound on some arc-length path. -/
def UniversalBigO (H : ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      TotalDiskLength γ r ≤ ENNReal.ofReal (C * H (CircleMaximum f r))

/-- Theorem A (4): an explicit form of `liminf log H(x) / log x > 0`. -/
def LogPowerLowerBound (H : ℝ → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ x : ℝ in atTop, 0 < H x ∧ α * Real.log x ≤ Real.log (H x)

/-- A menu is big-O universal: each transcendental entire function has a member and an
arc-length path with a big-O length bound. -/
def UniversalMenuBigO {ι : Type} (H : ι → ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ i : ι, ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      TotalDiskLength γ r ≤ ENNReal.ofReal (C * H i (CircleMaximum f r))

/-- A menu is little-o universal on escaping superpolynomial unit-speed paths. -/
def UniversalMenuLittleO {ι : Type} (H : ι → ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ i : ι, ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ Escape γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        TotalDiskLength γ r ≤ ENNReal.ofReal (δ * H i (CircleMaximum f r))

/-- Sizes of eventually dominating families in `ℕ → ℕ`. -/
def dominatingSizes : Set Cardinal.{0} :=
  {c | ∃ D : c.out → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ i : c.out, ∀ᶠ n in atTop, g n ≤ D i n}

/-- The dominating number, with the same body as
`Erdos514.CardinalPublication.minimumDominatingCardinal` (PALOMAR-2026-12-08-000076). -/
noncomputable def minimumDominatingCardinal : Cardinal.{0} :=
  sInf dominatingSizes

/-- Sizes of big-O universal menus of positive weak envelopes. -/
def weakMenuSizes : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℝ → ℝ,
    (∀ i, EnvelopePositive (H i) ∧ ¬ PowerLowerBound (H i)) ∧ UniversalMenuBigO H}

/-- Sizes of little-o universal menus of positive weak envelopes. -/
def weakMenuSizesLittleO : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℝ → ℝ,
    (∀ i, EnvelopePositive (H i) ∧ ¬ PowerLowerBound (H i)) ∧ UniversalMenuLittleO H}

noncomputable def minimumWeakMenuCardinal : Cardinal.{0} :=
  sInf weakMenuSizes

noncomputable def minimumWeakMenuCardinalLittleO : Cardinal.{0} :=
  sInf weakMenuSizesLittleO

/-! ### Definitions for Theorem C (the dual of Theorem B) -/

/-- `H` is a big-O length envelope for `f`: some arc-length path `γ` and constant `C` give
`L_γ(r) ≤ C · H(M_f(r))` eventually. This is the per-function body of `UniversalMenuBigO`. -/
def BigOEnvelope (H : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
    TotalDiskLength γ r ≤ ENNReal.ofReal (C * H (CircleMaximum f r))

/-- `H` is a little-o length envelope for `f` on one escaping superpolynomial unit-speed path.
This is the per-function body of `UniversalMenuLittleO`. -/
def LittleOEnvelope (H : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ Escape γ ∧
    (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
    ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      TotalDiskLength γ r ≤ ENNReal.ofReal (δ * H (CircleMaximum f r))

/-- Sizes of unbounded families in `ℕ → ℕ`: no single function eventually bounds them all. -/
def unboundedSizes : Set Cardinal.{0} :=
  {c | ∃ B : c.out → ℕ → ℕ, ∀ D : ℕ → ℕ, ∃ i : c.out, ∃ᶠ n in atTop, D n < B i n}

/-- The bounding number `𝔟`, built the same way as `minimumDominatingCardinal`. -/
noncomputable def boundingNumber : Cardinal.{0} :=
  sInf unboundedSizes

/-- Sizes of families of transcendental entire functions with no common positive weak
big-O envelope: every positive weak `H` fails for some member on every arc-length path. -/
def noCommonWeakSizes : Set Cardinal.{0} :=
  {c | ∃ F : c.out → ℂ → ℂ, (∀ i, Differentiable ℂ (F i) ∧ Transcendental ℂ[X] (F i)) ∧
    ∀ H : ℝ → ℝ, EnvelopePositive H → ¬ PowerLowerBound H → ∃ i, ¬ BigOEnvelope H (F i)}

/-- Sizes of families of transcendental entire functions with no common positive weak
little-o envelope on escaping superpolynomial unit-speed paths. -/
def noCommonWeakSizesLittleO : Set Cardinal.{0} :=
  {c | ∃ F : c.out → ℂ → ℂ, (∀ i, Differentiable ℂ (F i) ∧ Transcendental ℂ[X] (F i)) ∧
    ∀ H : ℝ → ℝ, EnvelopePositive H → ¬ PowerLowerBound H → ∃ i, ¬ LittleOEnvelope H (F i)}

noncomputable def minimumNoCommonWeakCardinal : Cardinal.{0} :=
  sInf noCommonWeakSizes

noncomputable def minimumNoCommonWeakCardinalLittleO : Cardinal.{0} :=
  sInf noCommonWeakSizesLittleO

/-! ### Transcendence and maximum modulus of the window functions -/

/-- A function that beats every polynomial on the positive real axis and has modulus
eventually at least one there is transcendental over `ℂ[X]`. This is the argument of
`Erdos514.DirectConstruction.transcendental_counterexample` with the witness abstracted. -/
theorem transcendental_of_littleO (F : ℂ → ℂ)
    (hpoly : ∀ p : ℂ[X], (fun x : ℝ => p.eval (x : ℂ)) =o[atTop] (fun x : ℝ => F (x : ℂ)))
    (hone : ∀ᶠ x : ℝ in atTop, 1 ≤ ‖F (x : ℂ)‖) : Transcendental ℂ[X] F := by
  rw [transcendental_iff]
  intro p hp
  by_contra hne
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hleading := Erdos514.DirectConstruction.one_bigO_polynomial hlc
  have hrel (x : ℝ) :
      (∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * F (x : ℂ) ^ i) +
      p.leadingCoeff.eval (x : ℂ) * F (x : ℂ) ^ p.natDegree = 0 := by
    have h := congrFun hp (x : ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa only [Finset.sum_range_succ, Finset.sum_apply, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, Polynomial.algebraMap_pi_self_eq_eval,
      Polynomial.coeff_natDegree] using h
  have hlower :
      (fun x : ℝ => ∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * F (x : ℂ) ^ i) =o[atTop]
      (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
        F (x : ℂ) ^ p.natDegree) := by
    apply IsLittleO.fun_sum
    intro i hi
    have hpow : (fun x : ℝ => F (x : ℂ) ^ (i + 1)) =O[atTop]
        (fun x : ℝ => F (x : ℂ) ^ p.natDegree) := by
      apply IsBigO.of_bound'
      filter_upwards [hone] with x hx
      simp only [norm_pow]
      exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi)
    have h₁ : (fun x : ℝ => (p.coeff i).eval (x : ℂ) *
        F (x : ℂ) ^ i) =o[atTop]
        (fun x : ℝ => F (x : ℂ) ^ (i + 1)) := by
      simpa only [pow_succ'] using (hpoly (p.coeff i)).mul_isBigO
        (isBigO_refl (fun x : ℝ => F (x : ℂ) ^ i) atTop)
    have h₂ : (fun x : ℝ => F (x : ℂ) ^ p.natDegree) =O[atTop]
        (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
          F (x : ℂ) ^ p.natDegree) := by
      simpa only [one_mul] using hleading.mul
        (isBigO_refl (fun x : ℝ => F (x : ℂ) ^ p.natDegree) atTop)
    exact (h₁.trans_isBigO hpow).trans_isBigO h₂
  obtain ⟨C, hC⟩ := hleading.bound
  have hpos : ∀ᶠ x : ℝ in atTop,
      0 < ‖p.leadingCoeff.eval (x : ℂ) * F (x : ℂ) ^ p.natDegree‖ := by
    filter_upwards [hC, hone] with x hx hf
    have hpne : p.leadingCoeff.eval (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hx
    have hfne : F (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hf
    exact norm_pos_iff.mpr (mul_ne_zero hpne (pow_ne_zero _ hfne))
  obtain ⟨x, hx⟩ := (hlower.eventuallyLT_norm_of_eventually_pos hpos).exists
  have heq := eq_neg_of_add_eq_zero_left (hrel x)
  rw [heq, norm_neg] at hx
  exact (lt_irrefl _ hx)

theorem pow_littleO_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (d : ℕ) :
    (fun x : ℝ => (x : ℂ) ^ d) =o[atTop] (fun x : ℝ => entire R (x : ℂ)) := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [(tendsto_series_div_pow_atTop hR d).eventually_ge_atTop (1 / c),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le, norm_entire_ofReal hR hx0.le]
  have hxd : 0 < x ^ d := pow_pos hx0 d
  rw [le_div_iff₀ hxd] at hx
  calc x ^ d = c * (1 / c * x ^ d) := by field_simp
    _ ≤ c * series R x := mul_le_mul_of_nonneg_left hx hc.le

theorem polynomial_littleO_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (p : ℂ[X]) :
    (fun x : ℝ => p.eval (x : ℂ)) =o[atTop] (fun x : ℝ => entire R (x : ℂ)) := by
  have hmono : (fun z : ℂ => p.leadingCoeff * z ^ p.natDegree) =O[cobounded ℂ]
      (fun z : ℂ => z ^ p.natDegree) := by
    apply IsBigO.of_bound ‖p.leadingCoeff‖
    exact Eventually.of_forall (fun z => by rw [norm_mul])
  have hp : (fun x : ℝ => p.eval (x : ℂ)) =O[atTop]
      (fun x : ℝ => (x : ℂ) ^ p.natDegree) :=
    ((Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).isBigO.trans
      hmono).comp_tendsto Erdos514.DirectConstruction.real_coe_cobounded
  exact hp.trans_isLittleO (pow_littleO_entire hR _)

/-- The window functions of Lemma 2 are transcendental entire functions. -/
theorem transcendental_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Transcendental ℂ[X] (entire R) := by
  refine transcendental_of_littleO _ (polynomial_littleO_entire hR) ?_
  filter_upwards [(tendsto_series_atTop hR).eventually_ge_atTop 1,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [norm_entire_ofReal hR hx0]
  exact hx

/-- The circle maximum of a window function is its positive-ray series. -/
theorem circleMaximum_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 ≤ r) :
    CircleMaximum (entire R) r = series R r := by
  have hg := isGreatest_norm_entire_sphere hR hr
  have hmem : ∀ z : {z : ℂ // ‖z‖ = r}, ‖entire R z‖ ≤ series R r := fun z =>
    hg.2 ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using z.2, rfl⟩
  have hz : ‖(r : ℂ)‖ = r := by simp [abs_of_nonneg hr]
  unfold CircleMaximum
  refine le_antisymm ?_ ?_
  · have : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨r, hz⟩⟩
    exact ciSup_le hmem
  · have hbdd : BddAbove (Set.range fun z : {z : ℂ // ‖z‖ = r} => ‖entire R z‖) :=
      ⟨series R r, by rintro _ ⟨z, rfl⟩; exact hmem z⟩
    calc series R r = ‖entire R (r : ℂ)‖ := (norm_entire_ofReal hR hr).symm
      _ ≤ _ := le_ciSup (f := fun z : {z : ℂ // ‖z‖ = r} => ‖entire R z‖) hbdd ⟨r, hz⟩

/-- The circle maximum of an entire function is monotone on `(0, ∞)`. -/
theorem circleMaximum_mono {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r ρ : ℝ} (hr : 0 < r)
    (hrρ : r ≤ ρ) : CircleMaximum f r ≤ CircleMaximum f ρ := by
  have : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨(r : ℂ), by simp [abs_of_pos hr]⟩⟩
  show (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖) ≤ CircleMaximum f ρ
  exact ciSup_le fun z => norm_le_circleMaximum_disk hf (lt_of_lt_of_le hr hrρ)
    (by rw [z.2]; exact hrρ)

theorem circleMaximum_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ CircleMaximum f r :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-! ### Theorem A -/

theorem universalBigO_of_universalLittleO {H : ℝ → ℝ} (h : UniversalLittleO H) :
    UniversalBigO H := by
  intro f hf ht
  obtain ⟨γ, hs, -, -, hδ⟩ := h f hf ht
  exact ⟨γ, hs, 1, hδ 1 one_pos⟩

/-- Theorem A, (1) ⇒ (3): a weak positive envelope is not universal. The witness is the
window function of `theoremA_not_length_bound` (ported from erdos-514 #104). -/
theorem powerLowerBound_of_universalBigO {H : ℝ → ℝ} (hHpos : EnvelopePositive H)
    (hU : UniversalBigO H) : PowerLowerBound H := by
  by_contra hweak
  have hR := weakRadius_pos H hweak
  obtain ⟨γ, hγ, C, hC⟩ :=
    hU (entire (weakRadius H hweak)) (differentiable_entire hR) (transcendental_entire hR)
  let s : ℕ → ℝ := fun n => (((seriesOrderIso hR).symm
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hxe, -⟩ := weakPoint_spec H hweak hn
    exact exp_two_mul_le_seriesOrderIso_symm hR hn _ (weakRadius_pow H hweak hn).ge hxe
  obtain ⟨n, h1, h2⟩ :=
    ((hs.eventually hC).and (theoremA_not_length_bound H hweak hHpos hγ C)).exists
  have hspos : 0 ≤ s n := le_of_lt ((seriesOrderIso hR).symm _).2
  rw [circleMaximum_entire hR hspos] at h1
  unfold TotalDiskLength at h1
  exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

theorem powerLowerBound_iff_log (H : ℝ → ℝ) : LogPowerLowerBound H ↔ PowerLowerBound H := by
  constructor
  · rintro ⟨α, hα, h⟩
    refine ⟨1, α, one_pos, hα, ?_⟩
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    obtain ⟨hH, hl⟩ := hx
    rw [one_mul, Real.rpow_def_of_pos hx0]
    calc Real.exp (Real.log x * α) ≤ Real.exp (Real.log (H x)) :=
          Real.exp_le_exp.2 (by rw [mul_comm]; exact hl)
      _ = H x := Real.exp_log hH
  · rintro ⟨c, α, hc, hα, h⟩
    refine ⟨α / 2, half_pos hα, ?_⟩
    filter_upwards [h, eventually_gt_atTop (0 : ℝ),
      (Tendsto.const_mul_atTop (half_pos hα) Real.tendsto_log_atTop).eventually_ge_atTop
        (-Real.log c)] with x hx hx0 hlog
    have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
    have hcx : 0 < c * x ^ α := mul_pos hc hxa
    refine ⟨hcx.trans_le hx, ?_⟩
    calc α / 2 * Real.log x ≤ Real.log c + α * Real.log x := by linarith
      _ = Real.log (c * x ^ α) := by
          rw [Real.log_mul hc.ne' hxa.ne', Real.log_rpow hx0]
      _ ≤ Real.log (H x) := Real.log_le_log hcx hx

/-- **Theorem A** (exact single-envelope classification). For an envelope positive on
`(0, ∞)`, the universal big-O bound on arbitrary arc-length paths, the universal little-o
bound on escaping superpolynomial unit-speed paths, an eventual power lower bound, and the
explicit logarithmic form of `liminf log H / log x > 0` are all equivalent. -/
theorem theoremA (H : ℝ → ℝ) (hHpos : EnvelopePositive H) :
    (UniversalBigO H ↔ PowerLowerBound H) ∧ (UniversalLittleO H ↔ PowerLowerBound H) ∧
      (LogPowerLowerBound H ↔ PowerLowerBound H) := by
  refine ⟨⟨powerLowerBound_of_universalBigO hHpos, fun h =>
      universalBigO_of_universalLittleO (universalLittleO_of_power_unconditional H h)⟩,
    ⟨fun h => powerLowerBound_of_universalBigO hHpos (universalBigO_of_universalLittleO h),
      universalLittleO_of_power_unconditional H⟩, powerLowerBound_iff_log H⟩

/-! ### Theorem B: upper bound -/

/-- The largest `n ≤ ⌊x⌋` with `h n ≤ ⌊x⌋` (or `0`). -/
noncomputable def stepIndex (h : ℕ → ℕ) (x : ℝ) : ℕ :=
  Nat.findGreatest (fun n => h n ≤ ⌊x⌋₊) ⌊x⌋₊

/-- Step envelope `x^(1/(k_h(x)+1))`: subpower, hence weak. -/
noncomputable def stepEnvelope (h : ℕ → ℕ) (x : ℝ) : ℝ :=
  x ^ (1 / ((stepIndex h x : ℝ) + 1))

theorem stepIndex_spec (h : ℕ → ℕ) (x : ℝ) (hk : stepIndex h x ≠ 0) :
    h (stepIndex h x) ≤ ⌊x⌋₊ :=
  Nat.findGreatest_of_ne_zero (P := fun n => h n ≤ ⌊x⌋₊) (n := ⌊x⌋₊) rfl hk

theorem le_stepIndex (h : ℕ → ℕ) {x : ℝ} {N : ℕ} (hN : N ≤ ⌊x⌋₊) (hh : h N ≤ ⌊x⌋₊) :
    N ≤ stepIndex h x :=
  Nat.le_findGreatest hN hh

theorem tendsto_stepIndex (h : ℕ → ℕ) : Tendsto (stepIndex h) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop ((max N (h N) : ℕ) : ℝ)] with x hx
  have hfl : max N (h N) ≤ ⌊x⌋₊ := Nat.le_floor hx
  exact le_stepIndex h (le_trans (le_max_left _ _) hfl) (le_trans (le_max_right _ _) hfl)

theorem stepEnvelope_pos (h : ℕ → ℕ) : EnvelopePositive (stepEnvelope h) :=
  fun _ hx => Real.rpow_pos_of_pos hx _

theorem stepEnvelope_weak (h : ℕ → ℕ) : ¬ PowerLowerBound (stepEnvelope h) := by
  rintro ⟨c, α, hc, hα, hb⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / α)
  have hNα : 1 / ((N : ℝ) + 1) ≤ α / 2 := by
    have h2 : 2 < (N : ℝ) * α := by rwa [div_lt_iff₀ hα] at hN
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpow : Tendsto (fun x : ℝ => x ^ (α / 2)) atTop atTop := tendsto_rpow_atTop (half_pos hα)
  obtain ⟨x, hx1, hxN, hxc, hxb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (((tendsto_stepIndex h).eventually_ge_atTop N).and
      ((hpow.eventually_gt_atTop (1 / c)).and hb))).exists
  have hx0 : (0 : ℝ) < x := by linarith
  have hk : 1 / ((stepIndex h x : ℝ) + 1) ≤ α / 2 := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hNα
    have : (N : ℝ) ≤ stepIndex h x := by exact_mod_cast hxN
    linarith
  have h1 : stepEnvelope h x ≤ x ^ (α / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hk
  have h2 : c * x ^ α = (c * x ^ (α / 2)) * x ^ (α / 2) := by
    rw [mul_assoc, ← Real.rpow_add hx0]
    congr 2
    ring
  have hgt : 1 < c * x ^ (α / 2) := by
    have := mul_lt_mul_of_pos_left hxc hc
    rwa [mul_one_div_cancel hc.ne'] at this
  have hpos : 0 < x ^ (α / 2) := Real.rpow_pos_of_pos hx0 _
  have h3 : x ^ (α / 2) < c * x ^ α := by
    rw [h2]
    nlinarith
  linarith

/-- The per-function core of the upper bounds of Theorems B and C. Each transcendental entire
`f` has a threshold sequence `h` such that the step envelope of any `D` eventually above `h`
is a little-o envelope for `f`. The thresholds come from `length_variant` with exponent and
constant `1/(n+1)`. -/
theorem exists_stepThreshold (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) :
    ∃ h : ℕ → ℕ, ∀ D : ℕ → ℕ, (∀ᶠ n in atTop, h n ≤ D n) →
      LittleOEnvelope (stepEnvelope D) f := by
  obtain ⟨γ, hspeed, hescape, hg, hb⟩ := length_variant f hf ht
  have hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero, div_one] using hg 0
  have hM := circleMaximum_tendsto_of_escape hf hval
  have hthr : ∀ n : ℕ, ∃ ρ : ℝ, ∀ r ≥ ρ, TotalDiskLength γ r ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1) * CircleMaximum f r ^ (1 / ((n : ℝ) + 1))) :=
    fun n => eventually_atTop.1 (hb _ (by positivity) _ (by positivity))
  choose ρ hρ using hthr
  refine ⟨fun n => ⌈CircleMaximum f (max (ρ n) 1)⌉₊ + 1, fun D hi => ?_⟩
  refine ⟨γ, hspeed, hescape, hg, fun δ hδ => ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hi
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / δ)
  filter_upwards [((tendsto_stepIndex D).comp hM).eventually_ge_atTop (max (max N0 N1) 1),
    eventually_ge_atTop (1 : ℝ)] with r hk hr1
  have hk' : max (max N0 N1) 1 ≤ stepIndex D (CircleMaximum f r) := hk
  set k := stepIndex D (CircleMaximum f r) with hkdef
  have hkN0 : N0 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk'
  have hkN1 : N1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk'
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk'
  have hk0 : k ≠ 0 := by omega
  have hM0 := circleMaximum_nonneg f r
  have hspec : D k ≤ ⌊CircleMaximum f r⌋₊ := stepIndex_spec D (CircleMaximum f r) hk0
  have hq := hN0 k hkN0
  have hlt : CircleMaximum f (max (ρ k) 1) < CircleMaximum f r := by
    have h1 : ((⌈CircleMaximum f (max (ρ k) 1)⌉₊ + 1 : ℕ) : ℝ) ≤ CircleMaximum f r :=
      (Nat.cast_le.2 (hq.trans hspec)).trans (Nat.floor_le hM0)
    push_cast at h1
    linarith [Nat.le_ceil (CircleMaximum f (max (ρ k) 1))]
  have hrρ : ρ k ≤ r := by
    by_contra hcon'
    have hcon : r < ρ k := lt_of_not_ge hcon'
    have : CircleMaximum f r ≤ CircleMaximum f (max (ρ k) 1) :=
      circleMaximum_mono hf (by linarith) (le_trans hcon.le (le_max_left _ _))
    linarith
  refine (hρ k r hrρ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hδk : 1 / ((k : ℝ) + 1) ≤ δ := by
    have hNk : (N1 : ℝ) ≤ k := by exact_mod_cast hkN1
    have h1 : 1 < (N1 : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hN1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  show 1 / ((k : ℝ) + 1) * CircleMaximum f r ^ (1 / ((k : ℝ) + 1)) ≤
    δ * CircleMaximum f r ^ (1 / ((k : ℝ) + 1))
  exact mul_le_mul_of_nonneg_right hδk (Real.rpow_nonneg hM0 _)

/-- Upper bound of Theorem B: the step envelopes of a dominating family form a little-o
universal menu. -/
theorem universalMenuLittleO_of_dominating {ι : Type} (D : ι → ℕ → ℕ)
    (hD : ∀ g : ℕ → ℕ, ∃ i : ι, ∀ᶠ n in atTop, g n ≤ D i n) :
    UniversalMenuLittleO (fun i => stepEnvelope (D i)) := by
  intro f hf ht
  obtain ⟨h, hh⟩ := exists_stepThreshold f hf ht
  obtain ⟨i, hi⟩ := hD h
  exact ⟨i, hh (D i) hi⟩

theorem universalMenuBigO_of_littleO {ι : Type} {H : ι → ℝ → ℝ}
    (h : UniversalMenuLittleO H) : UniversalMenuBigO H := by
  intro f hf ht
  obtain ⟨i, γ, hs, -, -, hδ⟩ := h f hf ht
  exact ⟨i, γ, hs, 1, hδ 1 one_pos⟩

/-! ### Theorem B: lower bound -/

/-- The window radii of the lower bounds of Theorems B and C, built from a target sequence `g`:
`R n ^ n = max (g n) (exp (2 n²))`. -/
noncomputable def windowRadius (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  (max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2))) ^ (1 / (n : ℝ))

theorem windowRadius_pos (g : ℕ → ℕ) (n : ℕ) : 0 < windowRadius g n :=
  Real.rpow_pos_of_pos (lt_max_of_lt_right (Real.exp_pos _)) _

/-- The core of the lower bounds of Theorems B and C. If `g` exceeds the ceilings of the
weak-envelope witness points of `H` infinitely often, the window function of `g` defeats `H`
on every arc-length path. -/
theorem not_bigOEnvelope_window (g : ℕ → ℕ) {H : ℝ → ℝ} (hHp : EnvelopePositive H)
    (hw : ¬ PowerLowerBound H) (hfreq : ∃ᶠ n in atTop, ⌈weakPoint H hw n⌉₊ < g n) :
    ¬ BigOEnvelope H (entire (windowRadius g)) := by
  rintro ⟨γ, hγ, C, hC⟩
  set R : ℕ → ℝ := windowRadius g
  have hmax : ∀ n : ℕ, 0 < max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2)) := fun n =>
    lt_max_of_lt_right (Real.exp_pos _)
  have hR : ∀ n, 0 < R n := fun n => Real.rpow_pos_of_pos (hmax n) _
  have hRpow : ∀ n : ℕ, 1 ≤ n → R n ^ n = max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2)) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    show ((max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2))) ^ (1 / (n : ℝ))) ^ n = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hmax n).le, one_div_mul_cancel hn0,
      Real.rpow_one]
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 hC
  have hexp2 : Tendsto (fun n : ℕ => Real.exp (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hexp1 : Tendsto (fun n : ℕ => Real.exp (n : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num)
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hgn, hn, he2, he1⟩ := (hfreq.and_eventually ((eventually_ge_atTop 1).and
    ((hexp2.eventually_ge_atTop (max ρ (2 * ‖γ 0‖))).and
      (hexp1.eventually_gt_atTop (max C 0))))).exists
  set x := weakPoint H hw n with hxdef
  have hx0 : 0 < x := weakPoint_pos H hw n
  obtain ⟨hxe, hHx⟩ := weakPoint_spec H hw hn
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by positivity)) hxe
  have hxR : x ≤ R n ^ n := by
    rw [hRpow n hn]
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌈x⌉₊ : ℝ) < g n := by exact_mod_cast hgn
    exact le_trans (le_of_lt (lt_of_le_of_lt h1 h2)) (le_max_left _ _)
  have hs1 := rpow_inv_le_seriesOrderIso_symm hR hn ⟨x, hx0⟩ hx1 hxR
  have hs2 := exp_two_mul_le_seriesOrderIso_symm hR hn ⟨x, hx0⟩ hxR hxe
  set s : ℝ := (((seriesOrderIso hR).symm ⟨x, hx0⟩ : Set.Ioi (0 : ℝ)) : ℝ) with hsdef
  have hspos : 0 < s := ((seriesOrderIso hR).symm ⟨x, hx0⟩).2
  have hHpos := hHp x hx0
  have hratio := half_exp_le_ratio hn hxe hHpos hHx hs1
    (le_trans (le_max_right _ _) (le_trans he2 hs2))
  rw [le_div_iff₀ hHpos] at hratio
  have hmid : max C 0 * H x < s - ‖γ 0‖ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right he1 hHpos) hratio
  have hlt : C * H x < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 0) hHpos.le) hmid
  have hpos' : 0 < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_nonneg (le_max_right C 0) hHpos.le) hmid
  have hb := hρ s (le_trans (le_max_left _ _) (le_trans he2 hs2))
  rw [circleMaximum_entire hR hspos.le, hsdef, series_seriesOrderIso_symm] at hb
  have hL := radial_length_lower_bound hγ s
  unfold TotalDiskLength at hb
  have := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos').2 hlt) hL
  exact lt_irrefl _ (lt_of_le_of_lt hb this)

/-- Lower bound of Theorem B. If a menu of positive weak envelopes is big-O universal, then
the ceilings of its weak-envelope witness points form a dominating family indexed by the same
type. Otherwise one window function, built from a sequence escaping every member's witnesses
infinitely often, defeats every member on every arc-length path. -/
theorem dominating_of_universalMenuBigO {ι : Type} (H : ι → ℝ → ℝ)
    (hpos : ∀ i, EnvelopePositive (H i)) (hw : ∀ i, ¬ PowerLowerBound (H i))
    (hU : UniversalMenuBigO H) :
    ∀ g : ℕ → ℕ, ∃ i : ι, ∀ᶠ n in atTop, g n ≤ ⌈weakPoint (H i) (hw i) n⌉₊ := by
  intro g
  by_contra hg
  have hfreq : ∀ i, ∃ᶠ n in atTop, ⌈weakPoint (H i) (hw i) n⌉₊ < g n := fun i => by
    have h := not_exists.1 hg i
    rw [not_eventually] at h
    exact h.mono fun n hn => not_le.1 hn
  obtain ⟨i, hi⟩ := hU (entire (windowRadius g)) (differentiable_entire (windowRadius_pos g))
    (transcendental_entire (windowRadius_pos g))
  exact not_bigOEnvelope_window g (hpos i) (hw i) (hfreq i) hi

/-! ### Theorem B -/

theorem dominatingSizes_nonempty : dominatingSizes.Nonempty := by
  let e : (Cardinal.mk (ℕ → ℕ)).out ≃ (ℕ → ℕ) :=
    Classical.choice (Cardinal.eq.1 (Cardinal.mk_out (Cardinal.mk (ℕ → ℕ))))
  exact ⟨Cardinal.mk (ℕ → ℕ), e, fun g => ⟨e.symm g, Eventually.of_forall fun n => by simp⟩⟩

/-- A little-o universal menu of positive weak (indeed subpower step) envelopes indexed by
the dominating number. -/
theorem exists_weakMenu_dominating :
    ∃ H : minimumDominatingCardinal.out → ℝ → ℝ,
      (∀ i, EnvelopePositive (H i) ∧ ¬ PowerLowerBound (H i)) ∧ UniversalMenuLittleO H := by
  obtain ⟨D, hD⟩ : minimumDominatingCardinal ∈ dominatingSizes :=
    csInf_mem dominatingSizes_nonempty
  exact ⟨fun i => stepEnvelope (D i), fun i => ⟨stepEnvelope_pos _, stepEnvelope_weak _⟩,
    universalMenuLittleO_of_dominating D hD⟩

/-- **Theorem B** (dominating-number threshold for weak menus). The least size of a universal
menu of positive weak envelopes is the dominating number, both for big-O bounds on arbitrary
arc-length paths and for little-o bounds on escaping superpolynomial unit-speed paths. -/
theorem theoremB :
    minimumWeakMenuCardinal = minimumDominatingCardinal ∧
      minimumWeakMenuCardinalLittleO = minimumDominatingCardinal := by
  obtain ⟨H, hH, hU⟩ := exists_weakMenu_dominating
  have hmemO : minimumDominatingCardinal ∈ weakMenuSizesLittleO := ⟨H, hH, hU⟩
  have hmemB : minimumDominatingCardinal ∈ weakMenuSizes :=
    ⟨H, hH, universalMenuBigO_of_littleO hU⟩
  have hlow : ∀ c ∈ weakMenuSizes, minimumDominatingCardinal ≤ c := by
    rintro c ⟨H', hH', hU'⟩
    exact csInf_le' ⟨_, dominating_of_universalMenuBigO H' (fun i => (hH' i).1)
      (fun i => (hH' i).2) hU'⟩
  have h1 : minimumDominatingCardinal ≤ minimumWeakMenuCardinal := le_csInf ⟨_, hmemB⟩ hlow
  have h2 : minimumWeakMenuCardinal ≤ minimumWeakMenuCardinalLittleO :=
    csInf_le_csInf (OrderBot.bddBelow _) ⟨_, hmemO⟩
      (fun c ⟨H', hH', hU'⟩ => ⟨H', hH', universalMenuBigO_of_littleO hU'⟩)
  have h3 : minimumWeakMenuCardinalLittleO ≤ minimumDominatingCardinal := csInf_le' hmemO
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

/-! ### Theorem C: the dual of Theorem B -/

theorem bigOEnvelope_of_littleOEnvelope {H : ℝ → ℝ} {f : ℂ → ℂ} (h : LittleOEnvelope H f) :
    BigOEnvelope H f := by
  obtain ⟨γ, hs, -, -, hδ⟩ := h
  exact ⟨γ, hs, 1, hδ 1 one_pos⟩

theorem unboundedSizes_nonempty : unboundedSizes.Nonempty := by
  let e : (Cardinal.mk (ℕ → ℕ)).out ≃ (ℕ → ℕ) :=
    Classical.choice (Cardinal.eq.1 (Cardinal.mk_out (Cardinal.mk (ℕ → ℕ))))
  refine ⟨Cardinal.mk (ℕ → ℕ), e, fun D => ⟨e.symm (fun n => D n + 1), ?_⟩⟩
  exact Frequently.of_forall fun n => by simp

/-- At the bounding number: the window functions of an unbounded family of size `𝔟` have no
common positive weak big-O envelope. A weak `H` gives the sequence `⌈weakPoint H n⌉`, some
member of the family exceeds it infinitely often, and that member's window defeats `H`. -/
theorem boundingNumber_mem_noCommonWeakSizes : boundingNumber ∈ noCommonWeakSizes := by
  obtain ⟨B, hB⟩ : boundingNumber ∈ unboundedSizes := csInf_mem unboundedSizes_nonempty
  refine ⟨fun i => entire (windowRadius (B i)), fun i =>
    ⟨differentiable_entire (windowRadius_pos _), transcendental_entire (windowRadius_pos _)⟩,
    fun H hHp hw => ?_⟩
  obtain ⟨i, hi⟩ := hB (fun n => ⌈weakPoint H hw n⌉₊)
  exact ⟨i, not_bigOEnvelope_window (B i) hHp hw hi⟩

/-- Below the bounding number: every family of transcendental entire functions with no common
positive weak little-o envelope has size at least `𝔟`. The threshold sequences of the members
from `exists_stepThreshold` form an unbounded family, since a bound `D` for them would make
`stepEnvelope D` a common positive weak little-o envelope. -/
theorem mem_unboundedSizes_of_noCommonWeakLittleO {c : Cardinal.{0}}
    (hc : c ∈ noCommonWeakSizesLittleO) : c ∈ unboundedSizes := by
  obtain ⟨F, hF, hno⟩ := hc
  choose h hh using fun i => exists_stepThreshold (F i) (hF i).1 (hF i).2
  refine ⟨h, fun D => ?_⟩
  by_contra hD
  obtain ⟨i, hi⟩ := hno (stepEnvelope D) (stepEnvelope_pos D) (stepEnvelope_weak D)
  refine hi (hh i D ?_)
  have h' := not_exists.1 hD i
  rw [not_frequently] at h'
  exact h'.mono fun n hn => not_lt.1 hn

/-- **Theorem C** (bounding-number threshold for common weak envelopes; the dual of
Theorem B). The least size of a family of transcendental entire functions with no common
positive weak envelope is the bounding number `𝔟`, both for big-O bounds on arbitrary
arc-length paths and for little-o bounds on escaping superpolynomial unit-speed paths.

The two halves reuse the two constructions of Theorem B: the step envelopes of
`exists_stepThreshold` and the window functions of `not_bigOEnvelope_window`. -/
theorem theoremC :
    minimumNoCommonWeakCardinal = boundingNumber ∧
      minimumNoCommonWeakCardinalLittleO = boundingNumber := by
  have hmemB : boundingNumber ∈ noCommonWeakSizes := boundingNumber_mem_noCommonWeakSizes
  have hsub : noCommonWeakSizes ⊆ noCommonWeakSizesLittleO := by
    rintro c ⟨F, hF, hno⟩
    refine ⟨F, hF, fun H hHp hw => ?_⟩
    obtain ⟨i, hi⟩ := hno H hHp hw
    exact ⟨i, fun h => hi (bigOEnvelope_of_littleOEnvelope h)⟩
  have hlow : ∀ c ∈ noCommonWeakSizesLittleO, boundingNumber ≤ c := fun c hc =>
    csInf_le' (mem_unboundedSizes_of_noCommonWeakLittleO hc)
  have h1 : boundingNumber ≤ minimumNoCommonWeakCardinalLittleO :=
    le_csInf ⟨_, hsub hmemB⟩ hlow
  have h2 : minimumNoCommonWeakCardinalLittleO ≤ minimumNoCommonWeakCardinal :=
    csInf_le_csInf (OrderBot.bddBelow _) ⟨_, hmemB⟩ hsub
  have h3 : minimumNoCommonWeakCardinal ≤ boundingNumber := csInf_le' hmemB
  exact ⟨le_antisymm h3 (h1.trans h2), le_antisymm (h2.trans h3) h1⟩

end Erdos514.LengthPublication

#print axioms Erdos514.LengthPublication.transcendental_entire
#print axioms Erdos514.LengthPublication.circleMaximum_entire
#print axioms Erdos514.LengthPublication.powerLowerBound_of_universalBigO
#print axioms Erdos514.LengthPublication.powerLowerBound_iff_log
#print axioms Erdos514.LengthPublication.theoremA
#print axioms Erdos514.LengthPublication.stepEnvelope_weak
#print axioms Erdos514.LengthPublication.universalMenuLittleO_of_dominating
#print axioms Erdos514.LengthPublication.dominating_of_universalMenuBigO
#print axioms Erdos514.LengthPublication.exists_weakMenu_dominating
#print axioms Erdos514.LengthPublication.theoremB
#print axioms Erdos514.LengthPublication.exists_stepThreshold
#print axioms Erdos514.LengthPublication.not_bigOEnvelope_window
#print axioms Erdos514.LengthPublication.theoremC
