module

public import Erdos514.LegacyCenteredDiskMap
public import Erdos514.HallFiniteDisk
public import Erdos514.PathLength
public import Erdos514.UnivalentRadialLength

@[expose] public section

/-! # Short-ascent assembly (L14) for Erdős 514(ii)

The repository's 514(ii) statement `PathLength.length_variant_of_time_power`
needs `ArcTime.UniformShortAscent`. Here that proposition is *derived* from
two explicit, `f`-independent-in-spirit inputs, using the Lean Hall estimate
(`HallFiniteDisk.disk_hall`, PR #70), the centred Riemann map and exact
boundary endpoint construction (PR #62), and the imported Riemann mapping
port on main:

* `SublevelSimplyConnected` (roadmap L15): components of sublevel sets of
  entire functions are simply connected;
* `UnivalentRadialLength` (roadmap L14b): for a univalent map of the disk
  omitting `z`, every angular set of measure at least `m` contains a
  direction whose image radius has variation at most `C(m)·|z - e 0|`.

Both are explicit propositions, NOT axioms. Neither is proved here. -/

open Set Metric MeasureTheory Filter Polynomial
open scoped ENNReal Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.ShortAscent

open Erdos514.HallAngularMeasure (angularVolume)

/-- Roadmap L15: every component of a strict sublevel set of an entire
function is simply connected (classically, by the maximum principle). -/
def SublevelSimplyConnected : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (B : ℝ) (a : ℂ), ‖f a‖ < B →
    IsSimplyConnected (connectedComponentIn {w | ‖f w‖ < B} a)

/-- Roadmap L14b: uniform radial length selection for univalent maps of
the unit disk, normalized by an omitted point. The written proof is the
area-only argument of `research/AreaOnlyCentralNormalization.md` (#69). -/
def UnivalentRadialLength : Prop :=
  ∀ m : ℝ, 0 < m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ e : OpenPartialHomeomorph ℂ ℂ, e.source = ball 0 1 →
      DifferentiableOn ℂ e (ball 0 1) → ∀ z : ℂ, z ∉ e.target →
      ∀ G : Set ℝ, ENNReal.ofReal m ≤ angularVolume G →
        ∃ θ ∈ G, eVariationOn (conformalRay e (Complex.exp ((θ : ℂ) * Complex.I)))
            (Ico 0 1) ≤ ENNReal.ofReal (C * ‖z - e 0‖)

theorem hallConstant_pos : 0 < HallFiniteDisk.hallConstant :=
  lt_of_lt_of_le (by positivity) HallFiniteDisk.hallConstant_ge

/-- **L14 assembly.** The uniform short-ascent proposition follows from
sublevel simple connectivity and univalent radial length selection, with
`b = 1 + π/(2 C_H)` and the length constant for angular mass `π`. -/
theorem uniformShortAscent_of (hsc : SublevelSimplyConnected)
    (hlen : UnivalentRadialLength) : ArcTime.UniformShortAscent := by
  obtain ⟨C, hC0, hC⟩ := hlen Real.pi Real.pi_pos
  have hCH := hallConstant_pos
  have hq : 0 < Real.pi / (2 * HallFiniteDisk.hallConstant) := by positivity
  refine ⟨1 + Real.pi / (2 * HallFiniteDisk.hallConstant), C, by linarith, hC0, ?_⟩
  intro f hf a z s t hs hst htb ha hz
  let U : Set ℂ := {w | ‖f w‖ < Real.exp t}
  let D := connectedComponentIn U a
  have haU : a ∈ U := by
    change ‖f a‖ < Real.exp t
    rw [ha]; exact Real.exp_lt_exp.mpr hst
  have hUo : IsOpen U := isOpen_lt hf.continuous.norm continuous_const
  have hDo : IsOpen D := hUo.connectedComponentIn
  have haD : a ∈ D := mem_connectedComponentIn haU
  have hzD : z ∉ D := fun h =>
    (not_lt.mpr hz) (connectedComponentIn_subset U a h)
  have hDne : D ≠ univ := fun h => hzD (h ▸ mem_univ z)
  obtain ⟨e, hes, het, he0, hed⟩ :=
    exists_centered_disk_map hDo (hsc f hf (Real.exp t) a haU) hDne haD
  let g : ℂ → ℂ := fun w => f (e w)
  have hg : AnalyticOnNhd ℂ g (ball 0 1) :=
    (hf.comp_differentiableOn hed).analyticOnNhd isOpen_ball
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, e w ∈ D := by
    intro w hw
    rw [← het]
    exact e.map_source (by rw [hes]; exact hw)
  have hg0 : g 0 ≠ 0 := by
    intro h
    have : ‖f a‖ = 0 := by
      have h' : f (e 0) = 0 := h
      rw [he0] at h'; rw [h', norm_zero]
    rw [ha] at this
    exact (Real.exp_pos s).ne' this
  have hgb : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ Real.exp t := fun w hw =>
    (connectedComponentIn_subset U a (hmaps w hw)).le
  have hL : 0 < t - s / 2 := by linarith
  have hall := HallFiniteDisk.disk_hall hg hg0 hgb hL
  have hdef : HallCanonical.deficit (Real.exp t) g 0 = t - s := by
    have : g 0 = f a := by simp only [g, he0]
    simp only [HallCanonical.deficit, this, ha, Real.log_exp]
  rw [hdef] at hall
  have hbudget : HallFiniteDisk.hallConstant * (t - s) / (t - s / 2) ≤ Real.pi := by
    rw [div_le_iff₀ hL]
    have h1 : t - s ≤ Real.pi / (2 * HallFiniteDisk.hallConstant) * s := by linarith
    have h2 : HallFiniteDisk.hallConstant *
        (Real.pi / (2 * HallFiniteDisk.hallConstant) * s) = Real.pi * (s / 2) := by
      field_simp
    calc HallFiniteDisk.hallConstant * (t - s)
        ≤ HallFiniteDisk.hallConstant *
            (Real.pi / (2 * HallFiniteDisk.hallConstant) * s) :=
          mul_le_mul_of_nonneg_left h1 hCH.le
      _ = Real.pi * (s / 2) := h2
      _ ≤ Real.pi * (t - s / 2) := by
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le; linarith
  let Bd := HallTruncation.badBelow (HallTruncation.radialModulus g)
    (Real.exp t * Real.exp (-(t - s / 2))) 1
  let G := Icc 0 (2 * Real.pi) \ Bd
  have hBd : angularVolume Bd ≤ ENNReal.ofReal Real.pi :=
    hall.trans (ENNReal.ofReal_le_ofReal hbudget)
  have hW : angularVolume (Icc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    simp only [angularVolume, Measure.restrict_apply measurableSet_Icc, inter_self,
      Real.volume_Icc, sub_zero]
  have hG : ENNReal.ofReal Real.pi ≤ angularVolume G := by
    have hcov : Icc 0 (2 * Real.pi) ⊆ G ∪ Bd := fun θ hθ => by
      by_cases hb : θ ∈ Bd
      · exact Or.inr hb
      · exact Or.inl ⟨hθ, hb⟩
    have h1 := (measure_mono (μ := angularVolume) hcov).trans
      (measure_union_le (μ := angularVolume) G Bd)
    rw [hW, show 2 * Real.pi = Real.pi + Real.pi by ring,
      ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le] at h1
    have h2 := h1.trans (add_le_add le_rfl hBd)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
  have hzt : z ∉ e.target := by rw [het]; exact hzD
  obtain ⟨θ, hθG, hθv⟩ := hC e hes hed z hzt G hG
  have hu : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hvar : BoundedVariationOn (conformalRay e (Complex.exp ((θ : ℂ) * Complex.I)))
      (Ico 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hθv
  have hlower : ∀ r ∈ Ico (0 : ℝ) 1, Real.exp (s / 2) ≤
      ‖f (conformalRay e (Complex.exp ((θ : ℂ) * Complex.I)) r)‖ := by
    intro r hr
    have hnb : θ ∉ Bd := hθG.2
    by_contra hlt
    apply hnb
    refine ⟨r, hr.1, hr.2, ?_⟩
    have hexp : Real.exp t * Real.exp (-(t - s / 2)) = Real.exp (s / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    exact lt_of_not_ge hlt
  obtain ⟨p, hp⟩ := finiteAscent_of_good_ray hf.continuous hs hst ha hu hes het he0
    hvar hlower
  refine ⟨p, ?_⟩
  have hd : ‖z - a‖ ≤ ‖a‖ + ‖z‖ := by
    have := norm_sub_le z a; linarith
  unfold ArcTime.variationClock
  rw [hp]
  rw [he0] at hθv
  calc (eVariationOn (conformalRay e (Complex.exp ((θ : ℂ) * Complex.I))) (Ico 0 1)).toReal
      ≤ C * ‖z - a‖ := ENNReal.toReal_le_of_le_ofReal (by positivity) hθv
    _ ≤ C * (‖a‖ + ‖z‖) := mul_le_mul_of_nonneg_left hd hC0

/-- **Erdős 514(ii), conditional on L15 and L14b.** For every transcendental
entire `f` there is an arc-length parametrized path to infinity along which
`f` grows faster than every power, with length in `|z| < r` at most
`δ · M_f(r)^ε` eventually. Hypotheses are explicit propositions, not axioms. -/
theorem erdos514_ii_of (hsc : SublevelSimplyConnected) (hlen : UnivalentRadialLength) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, PathLength.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          PathLength.lengthInDisc γ r ≤
            ENNReal.ofReal (δ * maxModulus f r ^ ε) :=
  PathLength.length_variant_of_time_power
    (ArcTime.time_power_escape_of_short_ascent (uniformShortAscent_of hsc hlen))

/-- **L14b proved.** Univalent radial length selection, from the normalized
version `normalized_radial_length` by the affine normalization
`H = (e - e 0)/‖z - e 0‖`. -/
theorem univalentRadialLength : UnivalentRadialLength := by
  intro m hm
  obtain ⟨C, hC0, hC⟩ := normalized_radial_length hm
  refine ⟨C, hC0, ?_⟩
  intro e hes hed z hz G hG
  have he0 : e 0 ∈ e.target := e.map_source (by rw [hes]; exact mem_ball_self one_pos)
  have hne : z ≠ e 0 := fun h => hz (h ▸ he0)
  set d := ‖z - e 0‖ with hddef
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let H : ℂ → ℂ := fun v => (e v - e 0) / (d : ℂ)
  have hHe : ∀ v, e v = e 0 + (d : ℂ) * H v := fun v => by
    simp only [H]; field_simp; ring
  have hH : NormalizedUnivalent H := {
    diff := (hed.sub_const _).div_const _
    inj := by
      intro x hx y hy hxy
      apply e.injOn (by rw [hes]; exact hx) (by rw [hes]; exact hy)
      rw [hHe x, hHe y, hxy]
    zero := by simp [H]
    omits := by
      refine ⟨(z - e 0) / (d : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, ← hddef, div_self hd.ne']
      · rintro ⟨v, hv, hvz⟩
        apply hz
        have : e v = z := by
          rw [hHe v, hvz]; field_simp; ring
        rw [← this]
        exact e.map_source (by rw [hes]; exact hv)
    isOpen := by
      intro r hr1
      have hsub : ball (0:ℂ) r ⊆ e.source := by
        rw [hes]; exact ball_subset_ball hr1.le
      have ho := e.isOpen_image_of_subset_source isOpen_ball hsub
      have heq : H '' ball 0 r = (fun y => e 0 + (d : ℂ) * y) ⁻¹' (e '' ball 0 r) := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v, hv, (hHe v)⟩
        · rintro ⟨v, hv, hvy⟩
          refine ⟨v, hv, ?_⟩
          have h2 : (d : ℂ) * H v = (d : ℂ) * y := by
            have := hHe v; rw [hvy] at this; linear_combination -this
          exact mul_left_cancel₀ hdC h2
      rw [heq]
      exact ho.preimage (by fun_prop) }
  obtain ⟨θ, hθG, hθv⟩ := hC H hH G hG
  refine ⟨θ, hθG, ?_⟩
  have hfun : conformalRay e (Complex.exp ((θ : ℂ) * Complex.I)) =
      (fun y => e 0 + (d : ℂ) * y) ∘ rayPath H (Complex.exp ((θ : ℂ) * Complex.I)) := by
    funext t
    simp only [conformalRay, rayPath, Function.comp_apply]
    exact hHe _
  rw [hfun]
  have hL : LipschitzWith (‖(d : ℂ)‖₊) (fun y : ℂ => e 0 + (d : ℂ) * y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, show e 0 + (d : ℂ) * x - (e 0 + (d : ℂ) * y) =
      (d : ℂ) * (x - y) by ring, norm_mul, coe_nnnorm]
  have hcomp := (hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le
    (g := rayPath H (Complex.exp ((θ : ℂ) * Complex.I))) (s := Ico 0 1) (mapsTo_univ _ _)
  refine hcomp.trans ?_
  have hnn : ((‖(d : ℂ)‖₊ : NNReal) : ℝ≥0∞) = ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hd.le]
  rw [hnn, mul_comm C, ENNReal.ofReal_mul hd.le]
  gcongr

/-- **L14 without L14b.** Uniform short ascent from sublevel simple
connectivity alone. -/
theorem uniformShortAscent_of_sublevel (hsc : SublevelSimplyConnected) :
    ArcTime.UniformShortAscent :=
  uniformShortAscent_of hsc univalentRadialLength

/-- **Erdős 514(ii) (length variant), conditional only on L15.** -/
theorem erdos514_ii_of_sublevel (hsc : SublevelSimplyConnected) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, PathLength.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          PathLength.lengthInDisc γ r ≤
            ENNReal.ofReal (δ * maxModulus f r ^ ε) :=
  erdos514_ii_of hsc univalentRadialLength

end Erdos514.ShortAscent
