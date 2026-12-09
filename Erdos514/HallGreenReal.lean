module

public import Mathlib
public import Erdos514.HallRealKernel

/-! The geometric input to the already-landed HallRealKernel module.
No duplicate scalar Green-log estimate: this file proves the real polar
distance formula and its denominator bound using Mathlib's sine chord
inequality. The remaining circular-coordinate transport is separate. -/

@[expose] public section

namespace Erdos514.HallGreenGeometry

noncomputable def polarDistSq (r q θ φ : ℝ) : ℝ :=
  (r * Real.cos θ - q * Real.cos φ)^2 +
    (r * Real.sin θ - q * Real.sin φ)^2

theorem polarDistSq_eq (r q θ φ : ℝ) :
    polarDistSq r q θ φ =
      (r-q)^2 + 2*r*q*(1-Real.cos (θ-φ)) := by
  unfold polarDistSq
  rw [Real.cos_sub]
  linear_combination r^2 * (Real.sin_sq_add_cos_sq θ) +
    q^2 * (Real.sin_sq_add_cos_sq φ)

/-- The actual complex squared distance for the real-coordinate
polar parametrization, before choosing a circular distance. -/
theorem complex_polarDistSq (r q θ φ : ℝ) :
    ‖(⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) -
      (⟨q * Real.cos φ, q * Real.sin φ⟩ : ℂ)‖^2 =
      polarDistSq r q θ φ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold polarDistSq
  change
    (r * Real.cos θ - q * Real.cos φ) *
      (r * Real.cos θ - q * Real.cos φ) +
    (r * Real.sin θ - q * Real.sin φ) *
      (r * Real.sin θ - q * Real.sin φ) = _
  ring

/-- Elementary sharp-order cosine bound on the principal angular
interval, from the sine chord inequality at half the angle. -/
theorem cosine_gap {d : ℝ} (hd : 0 ≤ d) (hπ : d ≤ Real.pi) :
    2*d^2/Real.pi^2 ≤ 1-Real.cos d := by
  have hsin := Real.mul_le_sin (show 0 ≤ d/2 by linarith)
    (show d/2 ≤ Real.pi/2 by linarith)
  have hratio : d/Real.pi ≤ Real.sin (d/2) := by
    calc
      d/Real.pi = 2/Real.pi*(d/2) := by ring
      _ ≤ _ := hsin
  have hsq : (d/Real.pi)^2 ≤ Real.sin (d/2)^2 :=
    pow_le_pow_left₀ (div_nonneg hd Real.pi_pos.le) hratio 2
  have hc := Real.cos_two_mul (d/2)
  rw [show 2*(d/2) = d by ring] at hc
  have he : 1-Real.cos d = 2*Real.sin (d/2)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq (d/2)]
  rw [div_pow] at hsq
  rw [he]
  calc
    2*d^2/Real.pi^2 = 2*(d^2/Real.pi^2) := by ring
    _ ≤ 2*Real.sin (d/2)^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Denominator needed by HallReal.outer_green_bound with K=2π².
The equality of cosines isolates the remaining angular quotient
identification; no false assumption that |θ-φ|≤π is made. -/
theorem outer_polar_denominator {r q θ φ d : ℝ}
    (hr : (1/4:ℝ) ≤ r) (hq : (1/2:ℝ) ≤ q)
    (hd : 0 ≤ d) (hπ : d ≤ Real.pi)
    (hcos : Real.cos (θ-φ) = Real.cos d) :
    (r-q)^2+d^2/(2*Real.pi^2) ≤ polarDistSq r q θ φ := by
  rw [polarDistSq_eq,hcos]
  have hgap := cosine_gap hd hπ
  have hnon : 0 ≤ 1-Real.cos d :=
    sub_nonneg.mpr (Real.cos_le_one d)
  have hprod : (1/8:ℝ) ≤ r*q := by
    calc
      (1/8:ℝ) = (1/4:ℝ)*(1/2:ℝ) := by norm_num
      _ ≤ r*(1/2:ℝ) := mul_le_mul_of_nonneg_right hr (by norm_num)
      _ ≤ r*q := mul_le_mul_of_nonneg_left hq (by linarith)
  have hmul : (1/4:ℝ)*(1-Real.cos d) ≤
      2*r*q*(1-Real.cos d) :=
    mul_le_mul_of_nonneg_right (by linarith) hnon
  have he : d^2/(2*Real.pi^2) =
      (1/4:ℝ)*(2*d^2/Real.pi^2) := by
    field_simp [Real.pi_pos.ne'] <;> ring
  rw [he]
  linarith

/-- Nonnegative numerator and the boundary-depth budget for r,q≤1. -/
theorem green_numerator {r q : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (1-r^2)*(1-q^2) ∧
      (1-r^2)*(1-q^2) ≤ 4*(1-r)*(1-q) := by
  have hrn : 0 ≤ 1-r^2 := sub_nonneg.mpr
    (by simpa using pow_le_pow_left₀ hr0 hr1 2)
  have hqn : 0 ≤ 1-q^2 := sub_nonneg.mpr
    (by simpa using pow_le_pow_left₀ hq0 hq1 2)
  have hrb : 1-r^2 ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  have hqb : 1-q^2 ≤ 2*(1-q) := by nlinarith [sq_nonneg (1-q)]
  refine ⟨mul_nonneg hrn hqn, ?_⟩
  calc
    _ ≤ (2*(1-r))*(1-q^2) := mul_le_mul_of_nonneg_right hrb hqn
    _ ≤ (2*(1-r))*(2*(1-q)) :=
      mul_le_mul_of_nonneg_left hqb (by linarith)
    _ = _ := by ring

/-- Center cost pays for the boundary depth of every outer zero. -/
theorem depth_le_center_cost {q : ℝ} (hq : 0 < q) :
    1-q ≤ Real.log (1/q) := by
  have h := Real.log_le_sub_one_of_pos hq
  rw [one_div, Real.log_inv]
  linarith

/-- Exact Green numerator identity in complex coordinates. No angle
choice or nonvanishing assumption is required for this polynomial identity. -/
theorem green_normSq_identity (a z : ℂ) :
    ‖1 - (starRingEnd ℂ) a * z‖^2 =
      ‖z-a‖^2 + (1-‖z‖^2)*(1-‖a‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The actual pinned Mathlib canonical factor has precisely the real
Green-log form used by HallRealKernel, away from its pole. -/
theorem canonicalFactor_green_log {a z : ℂ} (hza : z ≠ a) :
    Real.log ‖Complex.canonicalFactor 1 a z‖ =
      Real.log (1 + (1-‖z‖^2)*(1-‖a‖^2)/‖z-a‖^2)/2 := by
  have hnorm : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hden : ‖z-a‖^2 ≠ 0 := pow_ne_zero _ (ne_of_gt hnorm)
  have hfactor : Complex.canonicalFactor 1 a z =
      (1 - (starRingEnd ℂ) a * z)/(z-a) := by
    rw [Complex.canonicalFactor_apply]
    simp
  have hs : ‖Complex.canonicalFactor 1 a z‖^2 =
      1 + (1-‖z‖^2)*(1-‖a‖^2)/‖z-a‖^2 := by
    rw [hfactor, norm_div, div_pow, green_normSq_identity]
    field_simp [hden] <;> ring
  have hl := congrArg Real.log hs
  rw [Real.log_pow] at hl
  linarith

/-- Circular angular distance for two representatives in one full period.
Both endpoints may be used; they denote the same direction. -/
noncomputable def angularGap (θ φ : ℝ) : ℝ :=
  min |θ-φ| (2*Real.pi-|θ-φ|)

theorem angularGap_bounds {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    0 ≤ angularGap θ φ ∧ angularGap θ φ ≤ Real.pi := by
  have ha : |θ-φ| ≤ 2*Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold angularGap
  constructor
  · exact le_min (abs_nonneg _) (by linarith)
  · by_cases h : |θ-φ| ≤ Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

theorem angularGap_cos (θ φ : ℝ) :
    Real.cos (θ-φ) = Real.cos (angularGap θ φ) := by
  unfold angularGap
  by_cases h : |θ-φ| ≤ 2*Real.pi-|θ-φ|
  · rw [min_eq_left h, Real.cos_abs]
  · rw [min_eq_right (le_of_not_ge h)]
    calc
      Real.cos (θ-φ) = Real.cos |θ-φ| := (Real.cos_abs _).symm
      _ = Real.cos (-(|θ-φ|)) := (Real.cos_neg _).symm
      _ = Real.cos (2*Real.pi-|θ-φ|) := by
        rw [show 2*Real.pi-|θ-φ| = -|θ-φ|+2*Real.pi by ring, Real.cos_add_two_pi]

/-- Concrete polar point, avoiding a quotient-angle hypothesis. -/
noncomputable def polarPoint (r θ : ℝ) : ℂ :=
  ⟨r*Real.cos θ, r*Real.sin θ⟩

theorem polarPoint_norm_sq (r θ : ℝ) :
    ‖polarPoint r θ‖^2 = r^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (r*Real.cos θ)*(r*Real.cos θ) +
    (r*Real.sin θ)*(r*Real.sin θ) = r^2
  linear_combination r^2 * (Real.sin_sq_add_cos_sq θ)

/-- The denominator for the actual polar points now uses the explicit
wrapped angle, not a supplied cosine equality. -/
theorem outer_polarPoint_denominator {r q θ φ : ℝ}
    (hr : (1/4:ℝ) ≤ r) (hq : (1/2:ℝ) ≤ q)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    (r-q)^2+angularGap θ φ^2/(2*Real.pi^2) ≤
      ‖polarPoint r θ-polarPoint q φ‖^2 := by
  obtain ⟨hd,hπ⟩ := angularGap_bounds hθ0 hθ hφ0 hφ
  rw [show ‖polarPoint r θ-polarPoint q φ‖^2 =
      polarDistSq r q θ φ from complex_polarDistSq r q θ φ]
  exact outer_polar_denominator hr hq hd hπ (angularGap_cos θ φ)

/-- The actual canonical factor obeys the outer Green bound, with
explicit angles in a single period and no unproved geometric premise. -/
theorem outer_canonical_green_bound {r q θ φ : ℝ}
    (hr : (1/4:ℝ) ≤ r) (hr1 : r < 1)
    (hq : (1/2:ℝ) ≤ q) (hq1 : q < 1)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi)
    (hd : 0 < angularGap θ φ) :
    Real.log ‖Complex.canonicalFactor 1 (polarPoint q φ) (polarPoint r θ)‖ ≤
      4*Real.pi^2*(1-q)*(1-r)/((1-r)^2+angularGap θ φ^2) +
      (1/2:ℝ)*Real.log (1+16*Real.pi^2*(1-q)^2/angularGap θ φ^2) := by
  have hden := outer_polarPoint_denominator hr hq hθ0 hθ hφ0 hφ
  have hpos : 0 < angularGap θ φ^2/(2*Real.pi^2) := by positivity
  have hne : polarPoint r θ ≠ polarPoint q φ := by
    intro he
    rw [he, sub_self, norm_zero] at hden
    nlinarith [sq_nonneg (r-q)]
  obtain ⟨hU,hnum⟩ := green_numerator (by linarith : 0 ≤ r) hr1.le
    (by linarith : 0 ≤ q) hq1.le
  have hK : (4:ℝ) ≤ 2*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hden' : ((1-r)-(1-q))^2+angularGap θ φ^2/(2*Real.pi^2) ≤
      ‖polarPoint r θ-polarPoint q φ‖^2 := by
    rw [show ((1-r)-(1-q))^2=(r-q)^2 by ring]
    exact hden
  have h := Erdos514.HallReal.outer_green_bound
    (show 0 < 1-r by linarith) (show 0 < 1-q by linarith)
    hd hK hU hnum hden'
  rw [canonicalFactor_green_log hne, polarPoint_norm_sq, polarPoint_norm_sq]
  convert h using 1 <;> ring

end Erdos514.HallGreenGeometry

#print axioms Erdos514.HallGreenGeometry.polarDistSq_eq
#print axioms Erdos514.HallGreenGeometry.complex_polarDistSq
#print axioms Erdos514.HallGreenGeometry.cosine_gap
#print axioms Erdos514.HallGreenGeometry.outer_polar_denominator
#print axioms Erdos514.HallGreenGeometry.green_numerator
#print axioms Erdos514.HallGreenGeometry.depth_le_center_cost

#print axioms Erdos514.HallGreenGeometry.green_normSq_identity
#print axioms Erdos514.HallGreenGeometry.canonicalFactor_green_log

#print axioms Erdos514.HallGreenGeometry.angularGap_bounds
#print axioms Erdos514.HallGreenGeometry.angularGap_cos
#print axioms Erdos514.HallGreenGeometry.polarPoint_norm_sq
#print axioms Erdos514.HallGreenGeometry.outer_polarPoint_denominator
#print axioms Erdos514.HallGreenGeometry.outer_canonical_green_bound
