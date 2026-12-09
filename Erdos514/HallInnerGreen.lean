module

public import Erdos514.HallGreenReal
public import Erdos514.HallRealKernel

/-! Remaining pointwise Hall Green bounds, independent of the maximal
measure argument. All logarithms of actual factors are evaluated away
from poles; zero angular distance belongs to the finite exceptional
directions handled in the measure stage. -/

@[expose] public section

namespace Erdos514.HallGreenGeometry

theorem polarPoint_norm_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarPoint r θ‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (polarPoint_norm_sq r θ)

/-- A uniform squared distance lower bound along a ray, without a
lower bound on the radial coordinate. This weaker constant than the
sharp ray projection avoids a sine/cosine quadrant split. -/
theorem ray_distance_sq_lower {r q θ φ : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    (q*angularGap θ φ/(2*Real.pi))^2 ≤
      ‖polarPoint r θ-polarPoint q φ‖^2 := by
  obtain ⟨hd,hπ⟩ := angularGap_bounds hθ0 hθ hφ0 hφ
  have hcos := cosine_gap hd hπ
  have hnon : 0 ≤ 1-Real.cos (angularGap θ φ) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have hδ : 0 ≤ angularGap θ φ/(Real.pi) :=
    div_nonneg hd Real.pi_pos.le
  have hδ1 : angularGap θ φ/Real.pi ≤ 1 :=
    (div_le_iff₀ Real.pi_pos).2 (by simpa using hπ)
  have hsmall : (q*angularGap θ φ/(2*Real.pi))^2 ≤ (q/2)^2 := by
    have h := mul_le_mul_of_nonneg_left hδ1 (show 0 ≤ q/2 by positivity)
    have he : q*angularGap θ φ/(2*Real.pi) =
        q/2*(angularGap θ φ/Real.pi) := by ring
    rw [he]
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) hδ) (by linarith) 2
  rw [show ‖polarPoint r θ-polarPoint q φ‖^2 =
      polarDistSq r q θ φ from complex_polarDistSq r q θ φ,
    polarDistSq_eq, angularGap_cos θ φ]
  by_cases h : q/2 ≤ r
  · have hprod : q^2 ≤ 2*r*q := by
      have hmul := mul_le_mul_of_nonneg_right h hq
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hprod hnon
    have hcos' := mul_le_mul_of_nonneg_left hcos (sq_nonneg q)
    have he : (q*angularGap θ φ/(2*Real.pi))^2 =
        (1/8:ℝ)*(q^2*(2*angularGap θ φ^2/Real.pi^2)) := by ring
    rw [he]
    have hpos : 0 ≤ q^2*(2*angularGap θ φ^2/Real.pi^2) := by positivity
    nlinarith [sq_nonneg (r-q)]
  · have hsq : (q/2)^2 ≤ (q-r)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hterm : 0 ≤ 2*r*q*(1-Real.cos (angularGap θ φ)) := by positivity
    nlinarith

theorem ray_distance_lower {r q θ φ : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi) :
    q*angularGap θ φ/(2*Real.pi) ≤
      ‖polarPoint r θ-polarPoint q φ‖ := by
  have hd := (angularGap_bounds hθ0 hθ hφ0 hφ).1
  have h := ray_distance_sq_lower hr hq hθ0 hθ hφ0 hφ
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h

/-- Inner zero majorant: log(4π/(qd)). This is integrable in the
angular distance; its constant is harmless for q≤1/2. -/
theorem inner_canonical_green_bound {r q θ φ : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1/2)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2*Real.pi)
    (hd : 0 < angularGap θ φ) :
    Real.log ‖Complex.canonicalFactor 1 (polarPoint q φ) (polarPoint r θ)‖ ≤
      Real.log (4*Real.pi/(q*angularGap θ φ)) := by
  let a := polarPoint q φ
  let z := polarPoint r θ
  have ha : ‖a‖ = q := polarPoint_norm_of_nonneg hq.le φ
  have hz : ‖z‖ = r := polarPoint_norm_of_nonneg hr θ
  have hdist : q*angularGap θ φ/(2*Real.pi) ≤ ‖z-a‖ :=
    ray_distance_lower hr hq.le hθ0 hθ hφ0 hφ
  have hlow : 0 < q*angularGap θ φ/(2*Real.pi) := by positivity
  have hnorm : ‖1-(starRingEnd ℂ) a*z‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖(starRingEnd ℂ) a*z‖ := norm_sub_le _ _
      _ = 1+q*r := by rw [norm_one,norm_mul,RCLike.norm_conj,ha,hz]
      _ ≤ 2 := by
        have hqr := mul_le_mul_of_nonneg_left hr1 hq.le
        nlinarith
  have hfactor : Complex.canonicalFactor 1 a z =
      (1-(starRingEnd ℂ) a*z)/(z-a) := by
    rw [Complex.canonicalFactor_apply]
    simp
  have hratio : ‖Complex.canonicalFactor 1 a z‖ ≤
      4*Real.pi/(q*angularGap θ φ) := by
    rw [hfactor,norm_div]
    calc
      _ ≤ 2/‖z-a‖ := div_le_div_of_nonneg_right hnorm (norm_nonneg _)
      _ ≤ 2/(q*angularGap θ φ/(2*Real.pi)) :=
        div_le_div_of_nonneg_left (by norm_num) hlow hdist
      _ = _ := by
        field_simp [ne_of_gt hq, ne_of_gt hd, Real.pi_pos.ne'] <;> ring
  have hpos : 0 < ‖Complex.canonicalFactor 1 a z‖ := by
    rw [hfactor,norm_div]
    apply div_pos _ (hlow.trans_le hdist)
    apply norm_pos_iff.mpr
    intro he
    have hp : (starRingEnd ℂ) a*z = 1 := by linear_combination -he
    have hh : ‖(starRingEnd ℂ) a*z‖ = q*r := by
      rw [norm_mul,RCLike.norm_conj,ha,hz]
    rw [hp,norm_one] at hh
    have hqr := mul_le_mul_of_nonneg_left hr1 hq.le
    nlinarith
  exact Real.log_le_log hpos hratio

/-- The small-radius outer-zero case has no angular singularity.
This gives the missing r<1/4 portion of the outer majorant. -/
theorem small_radius_canonical_green_bound {a z : ℂ}
    (hz : ‖z‖ ≤ 1/4) (ha : 1/2 ≤ ‖a‖) (ha1 : ‖a‖ ≤ 1) :
    Real.log ‖Complex.canonicalFactor 1 a z‖ ≤ 16*(1-‖a‖) := by
  have hnorm : (1/4:ℝ) ≤ ‖z-a‖ := by
    have h := norm_sub_norm_le a z
    rw [norm_sub_rev] at h
    linarith
  have hne : z ≠ a := by
    intro he
    rw [he,sub_self,norm_zero] at hnorm
    norm_num at hnorm
  have hD : (1/16:ℝ) ≤ ‖z-a‖^2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/4 by norm_num) hnorm 2
    norm_num at h
    exact h
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hsqz : ‖z‖^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg z) hz1 2
  have hsqa : ‖a‖^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg a) ha1 2
  have hzn : 0 ≤ 1-‖z‖^2 := sub_nonneg.mpr (by simpa only [one_pow] using hsqz)
  have han : 0 ≤ 1-‖a‖^2 := sub_nonneg.mpr (by simpa only [one_pow] using hsqa)
  have hU : 0 ≤ (1-‖z‖^2)*(1-‖a‖^2) := mul_nonneg hzn han
  have hnum : (1-‖z‖^2)*(1-‖a‖^2) ≤ 2*(1-‖a‖) := by
    calc
      _ ≤ 1*(1-‖a‖^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖z‖]) han
      _ ≤ _ := by nlinarith [sq_nonneg (1-‖a‖)]
  rw [canonicalFactor_green_log hne]
  have h := Erdos514.HallReal.inner_radius_green_bound
    (show 0 ≤ 1-‖a‖ by linarith) hU hnum hD
  linarith

end Erdos514.HallGreenGeometry

#print axioms Erdos514.HallGreenGeometry.polarPoint_norm_of_nonneg
#print axioms Erdos514.HallGreenGeometry.ray_distance_sq_lower
#print axioms Erdos514.HallGreenGeometry.ray_distance_lower
#print axioms Erdos514.HallGreenGeometry.inner_canonical_green_bound
#print axioms Erdos514.HallGreenGeometry.small_radius_canonical_green_bound
