module
public import Erdos514.HallInnerGreen
public import Erdos514.HallAngularMeasure
public import Erdos514.HallSingularScale

@[expose] public section
open Set Metric MeasureTheory
open scoped ENNReal BigOperators

namespace Erdos514.HallZeroBudget
open Erdos514.HallGreenGeometry Erdos514.HallAngularMeasure
open Erdos514.HallSingularScale Erdos514.HallConvolution

noncomputable def singular (q φ θ : ℝ) : ℝ≥0∞ :=
  if q ≤ 1/2 then innerEnvelope q (angularGap θ φ)
  else outerEnvelope (4*Real.pi*(1-q)) (angularGap θ φ)

noncomputable def regular (q φ r θ : ℝ) : ℝ≥0∞ :=
  if q ≤ 1/2 then 0
  else ENNReal.ofReal (16*(1-q)+4*Real.pi^2*(1-q)*poisson (1-r) (angularGap θ φ))

noncomputable def budgetConstant : ℝ :=
  384*Real.pi + (6*Real.pi+24*Real.pi/Real.log 2)

theorem budgetConstant_nonneg : 0 ≤ budgetConstant := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold budgetConstant
  positivity

theorem gapMeasure_mass (φ : ℝ) :
    gapMeasure φ Set.univ = ENNReal.ofReal (2*Real.pi) := by
  unfold gapMeasure angularVolume
  rw [Measure.map_apply (continuous_gap φ).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

theorem measurable_inner (q : ℝ) : Measurable (innerEnvelope q) := by
  unfold innerEnvelope
  exact measurable_const.add (measurable_logEnvelope_zero _)

theorem measurable_outer (A : ℝ) : Measurable (outerEnvelope A) := by
  unfold outerEnvelope
  apply (measurable_logEnvelope_zero _).add
  unfold poisson
  fun_prop

theorem measurable_singular (q φ : ℝ) : Measurable (singular q φ) := by
  unfold singular
  split
  · exact (measurable_inner q).comp (continuous_gap φ).measurable
  · exact (measurable_outer _).comp (continuous_gap φ).measurable

/-- All finite-disk canonical Green factors are bounded by the same
radial-independent singular envelope plus a regular potential.
The zero-angle directions are explicitly excluded, rather than
assigning a junk logarithm to a pole. -/
theorem canonical_le_envelopes {q φ r θ : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) (hr1 : r < 1)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hd : 0 < angularGap θ φ) :
    ENNReal.ofReal (Real.log ‖Complex.canonicalFactor 1
      (polarPoint q φ) (polarPoint r θ)‖) ≤ singular q φ θ + regular q φ r θ := by
  by_cases hinner : q ≤ 1/2
  · have h := inner_canonical_green_bound hr hr1.le hq hinner hθ0 hθ hφ0 hφ hd
    rw [singular,regular,if_pos hinner,if_pos hinner,add_zero]
    exact (ENNReal.ofReal_le_ofReal h).trans (inner_log_le_envelope hq hinner hd)
  · have hq2 : (1/2:ℝ) ≤ q := le_of_lt (lt_of_not_ge hinner)
    have hy : 0 < 1-q := by linarith
    have hx : 0 < 1-r := by linarith
    have hp : 0 ≤ 4*Real.pi^2*(1-q)*poisson (1-r) (angularGap θ φ) := by
      unfold poisson
      positivity
    rw [singular,regular,if_neg hinner,if_neg hinner]
    by_cases hsmall : r ≤ 1/4
    · have hz : ‖polarPoint r θ‖ ≤ 1/4 := by
        rw [polarPoint_norm_of_nonneg hr]
        exact hsmall
      have ha : 1/2 ≤ ‖polarPoint q φ‖ := by
        rw [polarPoint_norm_of_nonneg hq.le]
        exact hq2
      have ha1 : ‖polarPoint q φ‖ ≤ 1 := by
        rw [polarPoint_norm_of_nonneg hq.le]
        exact hq1.le
      have h := small_radius_canonical_green_bound hz ha ha1
      rw [polarPoint_norm_of_nonneg hq.le] at h
      exact (ENNReal.ofReal_le_ofReal h).trans
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans (le_add_of_nonneg_left (by positivity)))
    · have h := outer_canonical_green_bound (le_of_lt (lt_of_not_ge hsmall))
        hr1 hq2 hq1 hθ0 hθ hφ0 hφ hd
      have he : (4*Real.pi*(1-q))^2 = 16*Real.pi^2*(1-q)^2 := by ring
      have henv := outerEnvelope_majorizes (show 0 < 4*Real.pi*(1-q) by positivity) hd
      rw [he] at henv
      have hreg : 4*Real.pi^2*(1-q)*(1-r)/((1-r)^2+angularGap θ φ^2) =
          4*Real.pi^2*(1-q)*poisson (1-r) (angularGap θ φ) := by
        unfold poisson
        ring
      rw [hreg] at h
      calc
        _ ≤ ENNReal.ofReal (4*Real.pi^2*(1-q)*poisson (1-r) (angularGap θ φ) +
            (1/2:ℝ)*Real.log (1+16*Real.pi^2*(1-q)^2/angularGap θ φ^2)) :=
          ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal (4*Real.pi^2*(1-q)*poisson (1-r) (angularGap θ φ)) +
            ENNReal.ofReal ((1/2:ℝ)*Real.log (1+16*Real.pi^2*(1-q)^2/angularGap θ φ^2)) :=
          ENNReal.ofReal_add_le
        _ ≤ _ := by
          rw [add_comm]
          exact add_le_add henv (ENNReal.ofReal_le_ofReal (by linarith))

/-- Singular angular mass for one zero, uniformly paid by its center
cost. The constant deliberately absorbs both regimes. -/
theorem singular_integral_le {q φ : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    (∫⁻ θ, singular q φ θ ∂angularVolume) ≤
      ENNReal.ofReal (budgetConstant*Real.log (1/q)) := by
  have hcost : 0 ≤ Real.log (1/q) :=
    Real.log_nonneg ((le_div_iff₀ hq).2 (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hinner : q ≤ 1/2
  · simp only [singular,if_pos hinner]
    rw [← lintegral_map (measurable_inner q) (continuous_gap φ).measurable]
    change (∫⁻ b, innerEnvelope q b ∂gapMeasure φ) ≤ _
    have hi := innerEnvelope_integral (gapMeasure φ) hq hinner
      (show (0:ℝ) ≤ 6 by norm_num)
      (fun s hs => gapMeasure_ball_le hφ0 hφ hs) (gapMeasure_mass φ).le
    refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold budgetConstant
    have hc : 0 ≤ 384*Real.pi*Real.log (1/q) := by positivity
    nlinarith
  · simp only [singular,if_neg hinner]
    rw [← lintegral_map (measurable_outer _) (continuous_gap φ).measurable]
    change (∫⁻ b, outerEnvelope (4*Real.pi*(1-q)) b ∂gapMeasure φ) ≤ _
    have ho := outerEnvelope_integral (gapMeasure φ)
      (show 0 < 4*Real.pi*(1-q) by positivity) (show (0:ℝ) ≤ 6 by norm_num)
      (fun s hs => gapMeasure_ball_le hφ0 hφ hs)
    refine ho.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = 384*Real.pi*(1-q) := by ring
      _ ≤ 384*Real.pi*Real.log (1/q) :=
        mul_le_mul_of_nonneg_left (depth_le_center_cost hq) (by positivity)
      _ ≤ _ := by
        unfold budgetConstant
        have hc : 0 ≤ (6*Real.pi+24*Real.pi/Real.log 2)*Real.log (1/q) := by positivity
        nlinarith

/-- The entire singular potential of a finite weighted zero family
has one center-deficit budget, independently of the number of zeros. -/
theorem finite_singular_budget {ι : Type*} (S : Finset ι)
    (q φ m : ι → ℝ)
    (hq : ∀ a ∈ S, 0 < q a ∧ q a < 1)
    (hφ : ∀ a ∈ S, 0 ≤ φ a ∧ φ a ≤ 2*Real.pi)
    (hm : ∀ a ∈ S, 0 ≤ m a) :
    (∫⁻ θ, ∑ a ∈ S, ENNReal.ofReal (m a)*singular (q a) (φ a) θ ∂angularVolume) ≤
      ENNReal.ofReal (budgetConstant * ∑ a ∈ S, m a*Real.log (1/q a)) := by
  classical
  rw [lintegral_finsetSum (f := fun a θ => ENNReal.ofReal (m a)*singular (q a) (φ a) θ) S
    (fun a _ => (measurable_singular (q a) (φ a)).const_mul _)]
  have hcost (a : ι) (ha : a ∈ S) : 0 ≤ Real.log (1/q a) :=
    Real.log_nonneg ((le_div_iff₀ (hq a ha).1).2 (by linarith [(hq a ha).2]))
  calc
    _ ≤ ∑ a ∈ S, ENNReal.ofReal (budgetConstant*(m a*Real.log (1/q a))) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [lintegral_const_mul _ (measurable_singular (q a) (φ a))]
      calc
        _ ≤ ENNReal.ofReal (m a)*ENNReal.ofReal (budgetConstant*Real.log (1/q a)) := by
          gcongr
          exact singular_integral_le (hq a ha).1 (hq a ha).2 (hφ a ha).1 (hφ a ha).2
        _ = _ := by
          rw [← ENNReal.ofReal_mul (hm a ha)]
          exact congrArg ENNReal.ofReal (by ring)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a ha =>
        mul_nonneg budgetConstant_nonneg (mul_nonneg (hm a ha) (hcost a ha)))]
      rw [Finset.mul_sum]

/-- The actual Mathlib Poisson kernel on a polar boundary point.
This covers both radial regimes with a uniform constant and the same
regular convolution kernel as the outer-zero terms. -/
theorem polar_poisson_bound {r θ φ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    poissonKernel 0 (polarPoint r θ) (polarPoint 1 φ) ≤
      2+4*Real.pi^2*poisson (1-r) (angularGap θ φ) := by
  have hx : 0 < 1-r := by linarith
  have hrn : 0 ≤ 1-r^2 := sub_nonneg.mpr
    (by simpa using pow_le_pow_left₀ hr hr1.le 2)
  have hrb : 1-r^2 ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  have hp : 0 ≤ 4*Real.pi^2*poisson (1-r) (angularGap θ φ) := by
    unfold poisson
    positivity
  rw [poissonKernel_def,sub_zero,sub_zero,polarPoint_norm_of_nonneg zero_le_one,
    polarPoint_norm_of_nonneg hr,norm_sub_rev]
  norm_num
  by_cases hlarge : (1/4:ℝ) ≤ r
  · have hd := outer_polarPoint_denominator hlarge (by norm_num : (1/2:ℝ) ≤ 1)
      hθ0 hθ hφ0 hφ
    have hK : 0 < 2*Real.pi^2 := by positivity
    have hK1 : 1 ≤ 2*Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hden : ((1-r)^2+angularGap θ φ^2)/(2*Real.pi^2) ≤
        ‖polarPoint r θ-polarPoint 1 φ‖^2 := by
      rw [add_div]
      have hdiv : (1-r)^2/(2*Real.pi^2) ≤ (1-r)^2 :=
        (div_le_iff₀ hK).2 (by
          have h := mul_le_mul_of_nonneg_right hK1 (sq_nonneg (1-r))
          nlinarith)
      have he : (1-r)^2=(r-1)^2 := by ring
      rw [he] at hdiv
      rw [he]
      linarith
    have h := Erdos514.HallReal.poisson_bound hx hK hrn hrb hden
    unfold poisson
    calc
      _ ≤ 2*(2*Real.pi^2)*(1-r)/((1-r)^2+angularGap θ φ^2) := h
      _ = 4*Real.pi^2*((1-r)/((1-r)^2+angularGap θ φ^2)) := by ring
      _ ≤ _ := by linarith
  · have hz : 3/4 ≤ ‖polarPoint r θ-polarPoint 1 φ‖ := by
      have h := norm_sub_norm_le (polarPoint 1 φ) (polarPoint r θ)
      rw [polarPoint_norm_of_nonneg zero_le_one,polarPoint_norm_of_nonneg hr,norm_sub_rev] at h
      linarith
    have hD : (1/2:ℝ) ≤ ‖polarPoint r θ-polarPoint 1 φ‖^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hz 2
      norm_num at h
      linarith
    have hnum : 1-r^2 ≤ 1 := by nlinarith [sq_nonneg r]
    have h := Erdos514.HallReal.fraction_le_of_bounds hrn hnum
      (by norm_num : (0:ℝ)<1/2) hD
    norm_num at h
    linarith

/-- Zero wrapped distance has only the three obvious representatives
in a single window, so every finite zero family can discard its
singular directions as a null set. -/
theorem zero_gap_subset (φ : ℝ) :
    {θ | angularGap θ φ = 0} ⊆ ({φ} : Set ℝ) ∪ {φ-2*Real.pi} ∪ {φ+2*Real.pi} := by
  intro θ h
  change angularGap θ φ = 0 at h
  unfold angularGap at h
  by_cases hb : |θ-φ| ≤ 2*Real.pi-|θ-φ|
  · rw [min_eq_left hb,abs_eq_zero] at h
    exact Or.inl (Or.inl (by simpa using sub_eq_zero.mp h))
  · rw [min_eq_right (le_of_not_ge hb)] at h
    by_cases hs : 0 ≤ θ-φ
    · rw [abs_of_nonneg hs] at h
      exact Or.inr (by simp; linarith)
    · rw [abs_of_neg (lt_of_not_ge hs)] at h
      exact Or.inl (Or.inr (by simp; linarith))

theorem zero_gap_null (φ : ℝ) :
    angularVolume {θ | angularGap θ φ = 0} = 0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ volume {θ | angularGap θ φ = 0} := Measure.restrict_apply_le _ _
    _ ≤ volume (({φ} : Set ℝ) ∪ {φ-2*Real.pi} ∪ {φ+2*Real.pi}) :=
      measure_mono (zero_gap_subset φ)
    _ ≤ volume (({φ} : Set ℝ) ∪ {φ-2*Real.pi}) + volume ({φ+2*Real.pi} : Set ℝ) :=
      measure_union_le _ _
    _ ≤ volume ({φ} : Set ℝ) + volume ({φ-2*Real.pi} : Set ℝ) +
        volume ({φ+2*Real.pi} : Set ℝ) := add_le_add_left (measure_union_le _ _) _
    _ = 0 := by simp

/-- Choose a canonical representative of the complex argument in
the same period used by the angular measure. -/
noncomputable def phase (a : ℂ) : ℝ :=
  if 0 ≤ a.arg then a.arg else a.arg+2*Real.pi

theorem phase_bounds (a : ℂ) : phase a ∈ Icc 0 (2*Real.pi) := by
  unfold phase
  have h1 := Complex.arg_le_pi a
  have h2 := Complex.neg_pi_lt_arg a
  have hp := Real.pi_pos
  split <;> constructor <;> linarith

theorem polarPoint_phase (a : ℂ) : polarPoint ‖a‖ (phase a) = a := by
  have hc : Real.cos (phase a) = Real.cos a.arg := by
    unfold phase
    split
    · rfl
    · exact Real.cos_add_two_pi _
  have hs : Real.sin (phase a) = Real.sin a.arg := by
    unfold phase
    split
    · rfl
    · exact Real.sin_add_two_pi _
  apply Complex.ext
  · change ‖a‖*Real.cos (phase a) = a.re
    rw [hc,Complex.norm_mul_cos_arg]
  · change ‖a‖*Real.sin (phase a) = a.im
    rw [hs,Complex.norm_mul_sin_arg]

/-- Match the exact radial parametrization already used by HallTruncation. -/
theorem polarPoint_eq_exp (r θ : ℝ) :
    polarPoint r θ = (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I) := by
  apply Complex.ext
  · simp [polarPoint,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
  · simp [polarPoint,Complex.mul_im,Complex.exp_ofReal_mul_I_im]

theorem angularGap_symm (θ φ : ℝ) : angularGap θ φ = angularGap φ θ := by
  unfold angularGap
  rw [abs_sub_comm θ φ]

end Erdos514.HallZeroBudget

#print axioms Erdos514.HallZeroBudget.budgetConstant_nonneg
#print axioms Erdos514.HallZeroBudget.gapMeasure_mass
#print axioms Erdos514.HallZeroBudget.measurable_inner
#print axioms Erdos514.HallZeroBudget.measurable_outer
#print axioms Erdos514.HallZeroBudget.measurable_singular
#print axioms Erdos514.HallZeroBudget.canonical_le_envelopes
#print axioms Erdos514.HallZeroBudget.singular_integral_le
#print axioms Erdos514.HallZeroBudget.finite_singular_budget

#print axioms Erdos514.HallZeroBudget.polar_poisson_bound
#print axioms Erdos514.HallZeroBudget.zero_gap_subset
#print axioms Erdos514.HallZeroBudget.zero_gap_null

#print axioms Erdos514.HallZeroBudget.phase_bounds
#print axioms Erdos514.HallZeroBudget.polarPoint_phase
#print axioms Erdos514.HallZeroBudget.polarPoint_eq_exp
#print axioms Erdos514.HallZeroBudget.angularGap_symm
