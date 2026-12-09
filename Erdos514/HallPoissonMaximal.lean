module

public import Erdos514.HallMaximal
public import Erdos514.HallConvolution
public import Erdos514.HallGreenReal

/-! Weak type for the Poisson maximal function of an arbitrary positive
measure on a circle, uniformly in the Poisson scale `x`. This combines
the dyadic convolution bound `HallConvolution.poisson_lintegral_le`
(L9) with the Vitali weak maximal bound
`HallMaximal.circle_weak_maximal_bound` (L10). Atoms are allowed, so
the measure may include point masses at holomorphic zeros. -/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Erdos514.HallPoissonMaximal
open Erdos514.HallConvolution Erdos514.HallMaximal Erdos514.HallGreenGeometry

/-- On the circle of period `T`, every ball of radius above `T/2`
is the whole circle. -/
theorem ball_eq_univ_of_half_lt {T : ℝ} [hT : Fact (0 < T)]
    (a : AddCircle T) {r : ℝ} (hr : T/2 < r) : ball a r = univ := by
  ext b
  simp only [mem_ball, mem_univ, iff_true]
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period T (x := b - a) hT.out.ne'
  rw [abs_of_pos hT.out] at h
  linarith

/-- Points where the Poisson integral at some scale exceeds `8*lam`
have a ball of radius at most `T/2` with mass at least `lam` times
the radius, provided the total mass is at most `lam*T/2`. -/
theorem poisson_bad_subset {T : ℝ} [Fact (0 < T)]
    (ν : Measure (AddCircle T)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmass : ν univ ≤ ENNReal.ofReal (lam*(T/2))) :
    {a : AddCircle T | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal (8*lam) <
        ∫⁻ b, ENNReal.ofReal (poisson x (dist b a)) ∂ν} ⊆
      {a : AddCircle T | ∃ r : ℝ, 0 < r ∧ r ≤ T/2 ∧
        ENNReal.ofReal (lam*r) ≤ ν (ball a r)} := by
  intro a ⟨x, hx, hbig⟩
  by_contra hno
  simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hno
  have hball : ∀ r : ℝ, 0 < r → ν (ball a r) ≤ ENNReal.ofReal (lam*r) := by
    intro r hr
    rcases le_or_gt r (T/2) with hrT | hrT
    · exact (hno r hr hrT).le
    · rw [ball_eq_univ_of_half_lt a hrT]
      exact hmass.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hrT.le hlam))
  exact absurd (poisson_lintegral_le ν a hx hlam hball) (not_le.mpr hbig)

/-- **Poisson maximal weak type on the circle.** For an arbitrary
positive measure `ν` on the circle of period `T` and `lam > 0`, the set
of points at which some Poisson integral `∫ x/(x²+d²) dν` exceeds
`8*lam` has Haar measure at most `(10/lam) * ν(circle)`. The exceptional
set is not assumed measurable; the bound is for outer measure. -/
theorem circle_poisson_weak_bound {T : ℝ} [hT : Fact (0 < T)]
    (ν : Measure (AddCircle T)) {lam : ℝ} (hlam : 0 < lam) :
    volume {a : AddCircle T | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal (8*lam) <
        ∫⁻ b, ENNReal.ofReal (poisson x (dist b a)) ∂ν} ≤
      ENNReal.ofReal (10/lam) * ν univ := by
  rcases le_or_gt (ν univ) (ENNReal.ofReal (lam*(T/2))) with hmass | hmass
  · calc
      _ ≤ volume {a : AddCircle T | ∃ r : ℝ, 0 < r ∧ r ≤ T/2 ∧
          ENNReal.ofReal (lam*r) ≤ ν (ball a r)} :=
        measure_mono (poisson_bad_subset ν hlam.le hmass)
      _ ≤ _ := circle_weak_maximal_bound ν (T/2) lam hlam
  · calc
      _ ≤ volume (univ : Set (AddCircle T)) := measure_mono (subset_univ _)
      _ = ENNReal.ofReal T := AddCircle.measure_univ T
      _ ≤ ENNReal.ofReal (10/lam) * ENNReal.ofReal (lam*(T/2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hT0 := hT.out
        rw [show 10/lam*(lam*(T/2)) = 5*T by field_simp; ring]
        linarith
      _ ≤ _ := by gcongr

/-- Complementary form: outside an exceptional set of Haar measure at
most `(10/lam) * ν(circle)`, every Poisson integral of `ν`, at every
scale, is at most `8*lam`. -/
theorem circle_poisson_good_bound {T : ℝ} [Fact (0 < T)]
    (ν : Measure (AddCircle T)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ E : Set (AddCircle T), volume E ≤ ENNReal.ofReal (10/lam) * ν univ ∧
      ∀ a ∉ E, ∀ x : ℝ, 0 < x →
        (∫⁻ b, ENNReal.ofReal (poisson x (dist b a)) ∂ν) ≤ ENNReal.ofReal (8*lam) := by
  refine ⟨_, circle_poisson_weak_bound ν hlam, ?_⟩
  intro a ha x hx
  by_contra h
  exact ha ⟨x, hx, not_le.mp h⟩

/-! ## Transfer to the one-period real model

`HallAngularMeasure` and the Green estimates use representatives in
`[0, 2π]` and the wrapped distance `angularGap`. The next lemmas
identify `angularGap` with the metric of `AddCircle (2π)` and transport
the weak bound to an arbitrary positive measure on the real line,
restricted to one closed period. -/

theorem angularGap_eq_dist {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    angularGap θ φ = dist (θ : AddCircle (2*Real.pi)) (φ : AddCircle (2*Real.pi)) := by
  have hp : (2*Real.pi) ≠ 0 := by positivity
  have hpa : |2*Real.pi| = 2*Real.pi := abs_of_pos (by positivity)
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  unfold angularGap
  set y := θ - φ with hy
  rcases le_or_gt |y| Real.pi with hs | hs
  · rw [(AddCircle.norm_coe_eq_abs_iff (2*Real.pi) hp).mpr (by rw [hpa]; linarith),
      min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hs ⊢
      have he : ((y : ℝ) : AddCircle (2*Real.pi)) = ((y - 2*Real.pi : ℝ) : AddCircle (2*Real.pi)) := by
        rw [← AddCircle.coe_add_period (2*Real.pi) (y - 2*Real.pi)]
        congr 1; ring
      rw [he, (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) hp).mpr
        (by rw [hpa, abs_le]; constructor <;> linarith),
        abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_neg hy0] at hs ⊢
      have he : ((y : ℝ) : AddCircle (2*Real.pi)) = ((y + 2*Real.pi : ℝ) : AddCircle (2*Real.pi)) :=
        (AddCircle.coe_add_period (2*Real.pi) y).symm
      rw [he, (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) hp).mpr
        (by rw [hpa, abs_le]; constructor <;> linarith),
        abs_of_nonneg (by linarith)]
      ring

local instance factTwoPiPos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- **Poisson maximal weak type, one-period real model.** For an
arbitrary positive measure `ν` on `ℝ` (atoms allowed) and `lam > 0`,
the set of angles `θ ∈ (0, 2π]` at which some Poisson integral
`∫_{[0,2π]} x/(x²+angularGap θ φ²) dν(φ)` exceeds `8*lam` has Lebesgue
measure at most `(10/lam) * ν([0,2π])`. Not assumed measurable. -/
theorem angular_poisson_weak_bound (ν : Measure ℝ) {lam : ℝ} (hlam : 0 < lam) :
    volume ({θ : ℝ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal (8*lam) <
        ∫⁻ φ in Icc 0 (2*Real.pi), ENNReal.ofReal (poisson x (angularGap θ φ)) ∂ν} ∩
        Ioc 0 (2*Real.pi)) ≤
      ENNReal.ofReal (10/lam) * ν (Icc 0 (2*Real.pi)) := by
  set T := 2*Real.pi with hT
  let e : ℝ → AddCircle T := fun t => (t : AddCircle T)
  have he : Measurable e := (AddCircle.continuous_mk' T).measurable
  let ν' : Measure (AddCircle T) := Measure.map e (ν.restrict (Icc 0 T))
  let S := {a : AddCircle T | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal (8*lam) <
        ∫⁻ b, ENNReal.ofReal (poisson x (dist b a)) ∂ν'}
  have hsub : {θ : ℝ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal (8*lam) <
        ∫⁻ φ in Icc 0 T, ENNReal.ofReal (poisson x (angularGap θ φ)) ∂ν} ∩ Ioc 0 T ⊆
        e ⁻¹' S ∩ Ioc 0 T := by
    rintro θ ⟨⟨x, hx, hbig⟩, hθ⟩
    refine ⟨⟨x, hx, ?_⟩, hθ⟩
    have hm : Measurable (fun b : AddCircle T =>
        ENNReal.ofReal (poisson x (dist b (e θ)))) := by
      unfold poisson
      fun_prop
    have heq : (∫⁻ b, ENNReal.ofReal (poisson x (dist b (e θ))) ∂ν') =
        ∫⁻ φ in Icc 0 T, ENNReal.ofReal (poisson x (angularGap θ φ)) ∂ν := by
      rw [lintegral_map hm he]
      refine setLIntegral_congr_fun measurableSet_Icc (fun φ hφ => ?_)
      rw [angularGap_eq_dist hθ.1.le hθ.2 hφ.1 hφ.2, dist_comm]
    rw [heq]
    exact hbig
  have hmp := AddCircle.measurePreserving_mk T 0
  rw [zero_add] at hmp
  calc
    _ ≤ volume (e ⁻¹' S ∩ Ioc 0 T) := measure_mono hsub
    _ ≤ (volume.restrict (Ioc 0 T)) (e ⁻¹' S) := Measure.le_restrict_apply _ _
    _ ≤ (Measure.map e (volume.restrict (Ioc 0 T))) S :=
      Measure.le_map_apply he.aemeasurable S
    _ = volume S := by rw [hmp.map_eq]
    _ ≤ ENNReal.ofReal (10/lam) * ν' univ := circle_poisson_weak_bound ν' hlam
    _ = ENNReal.ofReal (10/lam) * ν (Icc 0 T) := by
      rw [Measure.map_apply he MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]

/-- **Atomic case (outer zeros).** For finitely many directions
`φ i ∈ [0,2π]` with weights `w i ≥ 0` (e.g. `w = (1-|a|)` times the
multiplicity of a zero `a` of argument `φ`), the set of angles in
`(0,2π]` at which some weighted Poisson sum
`∑ w i · x/(x²+angularGap θ (φ i)²)` exceeds `8*lam` has Lebesgue
measure at most `(10/lam) * ∑ w i`. -/
theorem atomic_poisson_weak_bound {ι : Type*} (s : Finset ι) (φ : ι → ℝ)
    (w : ι → ℝ≥0∞) (hφ : ∀ i ∈ s, φ i ∈ Icc 0 (2*Real.pi)) {lam : ℝ} (hlam : 0 < lam) :
    volume ({θ : ℝ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal (8*lam) <
        ∑ i ∈ s, w i * ENNReal.ofReal (poisson x (angularGap θ (φ i)))} ∩
        Ioc 0 (2*Real.pi)) ≤
      ENNReal.ofReal (10/lam) * ∑ i ∈ s, w i := by
  let ν : Measure ℝ := ∑ i ∈ s, w i • Measure.dirac (φ i)
  have hint (θ x : ℝ) :
      (∫⁻ t in Icc 0 (2*Real.pi), ENNReal.ofReal (poisson x (angularGap θ t)) ∂ν) =
        ∑ i ∈ s, w i * ENNReal.ofReal (poisson x (angularGap θ (φ i))) := by
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (poisson x (angularGap θ t))) := by
      unfold poisson angularGap
      fun_prop
    rw [← lintegral_indicator measurableSet_Icc]
    simp only [ν, lintegral_finsetSum_measure, lintegral_smul_measure]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [lintegral_dirac' _ (hm.indicator measurableSet_Icc), indicator_of_mem (hφ i hi),
      smul_eq_mul]
  have hmass : ν (Icc 0 (2*Real.pi)) = ∑ i ∈ s, w i := by
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Measure.dirac_apply' _ measurableSet_Icc, indicator_of_mem (hφ i hi), Pi.one_apply,
      mul_one]
  have h := angular_poisson_weak_bound ν hlam
  simp only [hint, hmass] at h
  exact h

end Erdos514.HallPoissonMaximal
