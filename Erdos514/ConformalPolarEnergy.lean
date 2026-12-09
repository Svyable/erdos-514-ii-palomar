module

public import Mathlib
public import Erdos514.ShortAscentArea

/-! Conformal area and polar integration for the short-ascent proof.
The weighted maximum lemma is the local normalization step of the
Koebe-free area argument in research/KoebeFreeShortAscent.md. -/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Erdos514.ShortAscent

/-- The real determinant of multiplication by a complex scalar is
its squared complex norm. -/
theorem conformal_det (v : ℂ) :
    (v • (1 : ℂ →L[ℝ] ℂ)).det = ‖v‖^2 := by
  rw [← Complex.restrictScalars_toSpanSingleton]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

/-- The conformal change-of-variables budget, stated using the
ordinary complex derivative rather than a real derivative witness. -/
theorem conformal_area_budget {f v : ℂ → ℂ} {s t : Set ℂ}
    (hs : MeasurableSet s) (hd : ∀ z ∈ s, HasDerivWithinAt f (v z) s z)
    (hi : InjOn f s) (hst : f '' s ⊆ t) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in s, ENNReal.ofReal (‖v z‖^2) * g (f z) ∂volume) ≤
      ∫⁻ w in t, g w ∂volume := by
  have h := injective_area_budget hs
    (f' := fun z => v z • (1 : ℂ →L[ℝ] ℂ))
    (fun z hz => (hd z hz).complexToReal_fderiv) hi hst g
  simpa only [conformal_det, abs_pow, abs_norm] using h

/-- The polar area identity in angle-first form. This directly uses
the pinned Mathlib polar-coordinate Jacobian theorem. -/
theorem polar_area (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ∫⁻ r in Ioi (0:ℝ),
        ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) ∂volume ∂volume) =
      ∫⁻ z, g z ∂volume := by
  rw [← Complex.lintegral_comp_polarCoord_symm g, show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, setLIntegral_prod_symm]
  · rfl
  · apply Measurable.aemeasurable
    simp only [Complex.polarCoord_symm_apply]
    change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g ((p.1 : ℂ) *
      ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)))
    exact (measurable_fst.ennreal_ofReal).mul (hg.comp (by fun_prop))

/-- Weighted maximum on a closed disk. If h at its center is
nonzero, the maximizing point is interior, and h is at most twice
its maximizing value on a ball of half the remaining radius.
This gives the exact geometric input for the Koebe-free local
logarithmic derivative estimate. -/
theorem exists_weighted_maximum {h : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousOn h (closedBall z R)) (hz : h z ≠ 0) :
    ∃ a : ℂ, ∃ d m : ℝ,
      a ∈ ball z R ∧ d = R-dist a z ∧ m = ‖h a‖ ∧
      0 < d ∧ 0 < m ∧ R*‖h z‖ ≤ d*m ∧
      closedBall a (d/2) ⊆ closedBall z R ∧
      ∀ w ∈ closedBall a (d/2), ‖h w‖ ≤ 2*m := by
  let Q : ℂ → ℝ := fun w => (R-dist w z)*‖h w‖
  have hQ : ContinuousOn Q (closedBall z R) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn.mul hc.norm
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall z R).exists_isMaxOn
    ⟨z, mem_closedBall_self hR.le⟩ hQ
  let d := R-dist a z
  let m := ‖h a‖
  have hbase : R*‖h z‖ ≤ d*m := by
    simpa [Q,d,m] using hmax (mem_closedBall_self hR.le : z ∈ closedBall z R)
  have hpos : 0 < d*m := (mul_pos hR (norm_pos_iff.mpr hz)).trans_le hbase
  have hm0 : 0 ≤ m := norm_nonneg _
  have hd0 : 0 ≤ d := sub_nonneg.mpr ha
  have hd : 0 < d := by
    by_contra hh
    have he : d = 0 := le_antisymm (le_of_not_gt hh) hd0
    rw [he, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  have hm : 0 < m := by
    by_contra hh
    have he : m = 0 := le_antisymm (le_of_not_gt hh) hm0
    rw [he, mul_zero] at hpos
    exact (lt_irrefl _) hpos
  have ha' : a ∈ ball z R := by
    change dist a z < R
    dsimp [d] at hd
    linarith
  have hsub : closedBall a (d/2) ⊆ closedBall z R := by
    intro w hw
    have hw' : dist w a ≤ d/2 := hw
    change dist w z ≤ R
    have ht := dist_triangle w a z
    dsimp [d] at *
    linarith
  refine ⟨a,d,m,ha',rfl,rfl,hd,hm,hbase,hsub,?_⟩
  intro w hw
  have hdist : dist w a ≤ d/2 := hw
  have hrem : d/2 ≤ R-dist w z := by
    have ht := dist_triangle w a z
    dsimp [d] at *
    linarith
  have hval : (R-dist w z)*‖h w‖ ≤ d*m := hmax (hsub hw)
  have hh := (mul_le_mul_of_nonneg_right hrem (norm_nonneg (h w))).trans hval
  by_contra hn
  have hstrict := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0<d/2 by positivity)
  nlinarith

end Erdos514.ShortAscent
