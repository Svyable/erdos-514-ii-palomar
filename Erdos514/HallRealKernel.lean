module

public import Mathlib

/-! Pointwise real kernel estimates for the holomorphic Hall argument.
The outer-zero estimate uses only one split (x ≤ 2y versus x > 2y).
All divisions have positive denominators, and no log at a zero is used.
The geometric input D ≥ (x-y)^2+d²/K will later come from the polar
Green identity and the elementary cosine estimate with K=2π². -/

@[expose] public section

namespace Erdos514.HallReal

theorem fraction_le_of_bounds {u v D E : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hE : 0 < E) (hED : E ≤ D) :
    u/D ≤ v/E := by
  calc
    u/D ≤ u/E := div_le_div_of_nonneg_left hu hE hED
    _ ≤ v/E := div_le_div_of_nonneg_right huv hE.le

/-- The Green logarithm is at most its nonnegative argument increment. -/
theorem log_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1+u) ≤ u := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+u by linarith)
  linarith

/-- The key outer-zero estimate, without the extra angular case split.
In the near-boundary case x≤2y the singular majorant alone suffices.
Otherwise the radial separation supplies the regular Poisson kernel. -/
theorem outer_green_bound {x y d D U K : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (hK : 4 ≤ K) (hU : 0 ≤ U) (hnum : U ≤ 4*x*y)
    (hden : (x-y)^2 + d^2/K ≤ D) :
    (1/2:ℝ)*Real.log (1+U/D) ≤
      2*K*y*x/(x^2+d^2) + (1/2:ℝ)*Real.log (1+8*K*y^2/d^2) := by
  have hKp : 0 < K := by linarith
  have hd2 : 0 < d^2 := by positivity
  have hdk : 0 < d^2/K := div_pos hd2 hKp
  have hD : 0 < D := by linarith [sq_nonneg (x-y)]
  have hdK : d^2/K ≤ D := by linarith [sq_nonneg (x-y)]
  have hreg : 0 ≤ 2*K*y*x/(x^2+d^2) := by positivity
  have hsing : 0 ≤ (1/2:ℝ)*Real.log (1+8*K*y^2/d^2) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    have h : 0 ≤ 8*K*y^2/d^2 := by positivity
    linarith
  by_cases hxy : x ≤ 2*y
  · have hU' : U ≤ 8*y^2 := by
      have h := mul_le_mul_of_nonneg_right hxy (show 0 ≤ 4*y by positivity)
      nlinarith
    have hratio : U/D ≤ 8*K*y^2/d^2 := by
      calc
        U/D ≤ (8*y^2)/(d^2/K) := fraction_le_of_bounds hU hU' hdk hdK
        _ = _ := by field_simp <;> ring
    have hlog : Real.log (1+U/D) ≤ Real.log (1+8*K*y^2/d^2) :=
      Real.log_le_log (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left hlog (by norm_num)).trans
      (le_add_of_nonneg_left hreg)
  · have hsep : x^2 ≤ 4*(x-y)^2 := by
      have hxy' : 2*y < x := lt_of_not_ge hxy
      have h := mul_nonneg (show 0 ≤ x-2*y by linarith)
        (show 0 ≤ 3*x-2*y by linarith)
      nlinarith
    have hxK : x^2/K ≤ (x-y)^2 := by
      apply (div_le_iff₀ hKp).2
      exact hsep.trans (by
        calc
          4*(x-y)^2 ≤ K*(x-y)^2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
          _ = _ := mul_comm _ _)
    have hE : 0 < (x^2+d^2)/K := by positivity
    have hED : (x^2+d^2)/K ≤ D := by
      rw [add_div]
      linarith
    have hratio : U/D ≤ 4*K*x*y/(x^2+d^2) := by
      calc
        U/D ≤ (4*x*y)/((x^2+d^2)/K) := fraction_le_of_bounds hU hnum hE hED
        _ = _ := by field_simp <;> ring
    calc
      (1/2:ℝ)*Real.log (1+U/D) ≤ (1/2:ℝ)*(U/D) :=
        mul_le_mul_of_nonneg_left (log_one_add_le (div_nonneg hU hD.le)) (by norm_num)
      _ ≤ (1/2:ℝ)*(4*K*x*y/(x^2+d^2)) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 2*K*y*x/(x^2+d^2) := by ring
      _ ≤ _ := le_add_of_nonneg_right hsing

/-- Near the disk center the ordinary Green denominator is bounded
below by 1/16. This gives the simple uniform 16y estimate. -/
theorem inner_radius_green_bound {y D U : ℝ}
    (_hy : 0 ≤ y) (hU : 0 ≤ U) (hnum : U ≤ 2*y)
    (hD : (1/16:ℝ) ≤ D) :
    (1/2:ℝ)*Real.log (1+U/D) ≤ 16*y := by
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hratio := fraction_le_of_bounds hU hnum (by norm_num : (0:ℝ)<1/16) hD
  have hlog := log_one_add_le (div_nonneg hU hDp.le)
  norm_num at hratio
  linarith

/-- Elementary Poisson-kernel comparison from a denominator bound. -/
theorem poisson_bound {x d D U K : ℝ}
    (hx : 0 < x) (hK : 0 < K) (hU : 0 ≤ U) (hnum : U ≤ 2*x)
    (hden : (x^2+d^2)/K ≤ D) :
    U/D ≤ 2*K*x/(x^2+d^2) := by
  have hE : 0 < (x^2+d^2)/K := by positivity
  calc
    U/D ≤ (2*x)/((x^2+d^2)/K) := fraction_le_of_bounds hU hnum hE hden
    _ = _ := by field_simp <;> ring

end Erdos514.HallReal
