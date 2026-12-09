module

public import Erdos514.HallGreenReal
public import Erdos514.HallConvolution

/-! A one-period angular measure and its pushforward by wrapped
distance. This is the bridge from pointwise Green estimates to the
already verified dyadic integral estimates. No circle metric instance,
quotient-space API or exact logarithmic antiderivative is required. -/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Erdos514.HallAngularMeasure
open Erdos514.HallGreenGeometry

noncomputable def angularVolume : Measure ℝ :=
  volume.restrict (Icc 0 (2*Real.pi))

noncomputable def gapMeasure (φ : ℝ) : Measure ℝ :=
  Measure.map (fun θ => angularGap θ φ) angularVolume

theorem continuous_gap (φ : ℝ) : Continuous (fun θ => angularGap θ φ) := by
  unfold angularGap
  fun_prop

/-- A wrapped arc in a single period lies in at most three ordinary
real balls. This handles the seam, including both representatives of
the endpoint, without making any claim about their distinctness. -/
theorem wrapped_arc_subset {φ h : ℝ}
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) (hh : 0 < h) :
    ((fun θ => angularGap θ φ) ⁻¹' ball (0:ℝ) h) ∩ Icc 0 (2*Real.pi) ⊆
      ball φ h ∪ ball (φ-2*Real.pi) h ∪ ball (φ+2*Real.pi) h := by
  intro θ hθ
  obtain ⟨hgap,hθ⟩ := hθ
  have hd : 0 ≤ angularGap θ φ :=
    (angularGap_bounds hθ.1 hθ.2 hφ0 hφ).1
  have hsmall : angularGap θ φ < h := by
    change angularGap θ φ ∈ ball (0:ℝ) h at hgap
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hd] using hgap
  have htotal : |θ-φ| ≤ 2*Real.pi := abs_le.mpr ⟨by linarith [hθ.1,hθ.2],
    by linarith [hθ.1,hθ.2]⟩
  unfold angularGap at hsmall
  rcases lt_or_ge |θ-φ| h with hnear | hfar
  · left
    left
    simpa [Metric.mem_ball,Real.dist_eq] using hnear
  · have hw : 2*Real.pi-|θ-φ| < h := by
      by_contra hn
      exact (not_lt_of_ge (le_min hfar (le_of_not_gt hn))) hsmall
    by_cases hs : 0 ≤ θ-φ
    · right
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      rw [abs_of_nonneg hs] at hw htotal
      constructor <;> linarith
    · left
      right
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      rw [abs_of_neg (lt_of_not_ge hs)] at hw htotal
      constructor <;> linarith

/-- Linear ball-mass bound for the pushforward distance measure.
The factor six deliberately avoids disjointness and exact arc-length
bookkeeping; all constants remain absolute. -/
theorem gapMeasure_ball_le {φ h : ℝ}
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) (hh : 0 < h) :
    gapMeasure φ (ball (0:ℝ) h) ≤ ENNReal.ofReal (6*h) := by
  unfold gapMeasure angularVolume
  rw [Measure.map_apply (continuous_gap φ).measurable measurableSet_ball,
    Measure.restrict_apply' measurableSet_Icc]
  calc
    _ ≤ volume (ball φ h ∪ ball (φ-2*Real.pi) h ∪ ball (φ+2*Real.pi) h) :=
      measure_mono (wrapped_arc_subset hφ0 hφ hh)
    _ ≤ volume (ball φ h ∪ ball (φ-2*Real.pi) h) +
        volume (ball (φ+2*Real.pi) h) := measure_union_le _ _
    _ ≤ volume (ball φ h) + volume (ball (φ-2*Real.pi) h) +
        volume (ball (φ+2*Real.pi) h) :=
      add_le_add_left (measure_union_le _ _) _
    _ = _ := by
      rw [Real.volume_ball,Real.volume_ball,Real.volume_ball,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact congrArg ENNReal.ofReal (by ring : (2*h+2*h)+2*h = 6*h)

theorem measurable_logEnvelope_zero (A : ℝ) :
    Measurable (Erdos514.HallConvolution.logEnvelope (0:ℝ) A) := by
  unfold Erdos514.HallConvolution.logEnvelope
  exact Measurable.tsum (fun n => measurable_const.indicator measurableSet_ball)

/-- Angular integrability of the extended logarithmic envelope with
a bound proportional to its scale A. It is valid at the seam and at
the singular direction, where the envelope may be infinite. -/
theorem angular_logEnvelope_integral {φ A : ℝ}
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) (hA : 0 < A) :
    (∫⁻ θ, Erdos514.HallConvolution.logEnvelope (0:ℝ) A (angularGap θ φ)
      ∂angularVolume) ≤ ENNReal.ofReal (24*A) := by
  rw [← lintegral_map (measurable_logEnvelope_zero A) (continuous_gap φ).measurable]
  change (∫⁻ b, Erdos514.HallConvolution.logEnvelope (0:ℝ) A b
    ∂gapMeasure φ) ≤ _
  have h := Erdos514.HallConvolution.logEnvelope_lintegral_le
    (gapMeasure φ) (0:ℝ) hA (show (0:ℝ) ≤ 6 by norm_num)
    (fun h hh => gapMeasure_ball_le hφ0 hφ hh)
  convert h using 1 <;> ring

/-- Transport the dyadic Poisson integral bound to angular distance.
This is the Lebesgue angular-volume case (not yet the arbitrary
positive boundary-data/atomic measure maximal inequality). -/
theorem angular_poisson_integral {φ x : ℝ}
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) (hx : 0 < x) :
    (∫⁻ θ, ENNReal.ofReal (Erdos514.HallConvolution.poisson x
      (dist (angularGap θ φ) (0:ℝ))) ∂angularVolume) ≤
      ENNReal.ofReal 48 := by
  have hm : Measurable (fun b : ℝ => ENNReal.ofReal
      (Erdos514.HallConvolution.poisson x (dist b 0))) := by
    unfold Erdos514.HallConvolution.poisson
    fun_prop
  rw [← lintegral_map hm (continuous_gap φ).measurable]
  change (∫⁻ b, ENNReal.ofReal (Erdos514.HallConvolution.poisson x
      (dist b (0:ℝ))) ∂gapMeasure φ) ≤ _
  have h := Erdos514.HallConvolution.poisson_lintegral_le
    (gapMeasure φ) (0:ℝ) hx (show (0:ℝ) ≤ 6 by norm_num)
    (fun h hh => gapMeasure_ball_le hφ0 hφ hh)
  norm_num at h ⊢
  exact h

end Erdos514.HallAngularMeasure

#print axioms Erdos514.HallAngularMeasure.continuous_gap
#print axioms Erdos514.HallAngularMeasure.wrapped_arc_subset
#print axioms Erdos514.HallAngularMeasure.gapMeasure_ball_le
#print axioms Erdos514.HallAngularMeasure.measurable_logEnvelope_zero
#print axioms Erdos514.HallAngularMeasure.angular_logEnvelope_integral
#print axioms Erdos514.HallAngularMeasure.angular_poisson_integral
