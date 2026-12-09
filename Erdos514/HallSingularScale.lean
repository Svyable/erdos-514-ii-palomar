module

public import Erdos514.HallConvolution
public import Erdos514.HallRealKernel

/-! Scale-sensitive majorants for the singular Hall kernels.
The outer logarithm splits into a shrinking-ball log envelope plus
one Poisson kernel of the same scale. This avoids an improper
integral or a special antiderivative. All pointwise comparisons
are restricted to positive distance; the extended envelope handles
the singular direction in the later measure argument. -/

@[expose] public section
open scoped ENNReal
namespace Erdos514.HallSingularScale

open Erdos514.HallConvolution

/-- Near the singularity the logarithm is bounded by a single
positive logarithm at twice the scale. -/
theorem outer_log_near {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (h : d ≤ A) :
    (1/2:ℝ)*Real.log (1+A^2/d^2) ≤ Real.log (2*A/d) := by
  have hx : 1 ≤ A/d := (le_div_iff₀ hd).2 (by simpa using h)
  have hx2 : (1:ℝ) ≤ (A/d)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hx 2
  have harg : 1+A^2/d^2 ≤ (2*A/d)^2 := by
    rw [← div_pow, show 2*A/d=2*(A/d) by ring]
    nlinarith
  have hl := Real.log_le_log (show 0 < 1+A^2/d^2 by positivity) harg
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith

/-- Away from the singularity the same logarithm is bounded by
a Poisson kernel multiplied by its scale. -/
theorem outer_log_far {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (h : A ≤ d) :
    (1/2:ℝ)*Real.log (1+A^2/d^2) ≤ A*poisson A d := by
  have hs := pow_le_pow_left₀ hA.le h 2
  have hden : A^2+d^2 ≤ 2*d^2 := by linarith
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg A)
    (show 0 < A^2+d^2 by positivity) hden
  calc
    _ ≤ (1/2:ℝ)*(A^2/d^2) :=
      mul_le_mul_of_nonneg_left
        (Erdos514.HallReal.log_one_add_le (by positivity)) (by norm_num)
    _ = A^2/(2*d^2) := by ring
    _ ≤ A^2/(A^2+d^2) := hdiv
    _ = A*poisson A d := by unfold poisson; ring

/-- A uniform pointwise extended majorant for the outer logarithm.
Its angular integral is O(A), by the previously proved dyadic
log-envelope and Poisson integral bounds. -/
theorem outer_log_le_envelope {A d : ℝ} (hA : 0 < A) (hd : 0 < d) :
    ENNReal.ofReal ((1/2:ℝ)*Real.log (1+A^2/d^2)) ≤
      logEnvelope (0:ℝ) (2*A) d + ENNReal.ofReal (A*poisson A d) := by
  by_cases h : d ≤ A
  · have hdist : dist d (0:ℝ) = d := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hd]
    have hb := log_le_envelope (0:ℝ) d
      (show 0 < 2*A by positivity) (show 0 < dist d (0:ℝ) by rwa [hdist])
    rw [hdist] at hb
    exact (ENNReal.ofReal_le_ofReal (outer_log_near hA hd h)).trans
      (hb.trans (le_add_of_nonneg_right (by positivity)))
  · exact (ENNReal.ofReal_le_ofReal (outer_log_far hA hd (le_of_not_ge h))).trans
      (le_add_of_nonneg_left (by positivity))

/-- The fixed inner logarithmic constant is paid by the central
cost, because q≤1/2. No factor proportional to the number of
zeros survives independently of the center budget. -/
theorem inner_constant_le_cost {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/2) :
    Real.log (4/q) ≤ 3*Real.log (1/q) := by
  have h2 : 2 ≤ 1/q := (le_div_iff₀ hq).2 (by linarith)
  have hl := Real.log_le_log (show (0:ℝ)<2 by norm_num) h2
  have he : 4/q = (2:ℝ)^2*(1/q) := by ring
  rw [he,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith only [hl]

/-- Inner-zero pointwise envelope: one fixed-scale log envelope
plus three times the center cost. -/
theorem inner_log_le_envelope {q d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1/2) (hd : 0 < d) :
    ENNReal.ofReal (Real.log (4*Real.pi/(q*d))) ≤
      ENNReal.ofReal (3*Real.log (1/q)) + logEnvelope (0:ℝ) Real.pi d := by
  have hcost := inner_constant_le_cost hq hq1
  have he : 4*Real.pi/(q*d) = (4/q)*(Real.pi/d) := by ring
  have hnon : 0 ≤ 3*Real.log (1/q) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    exact (le_div_iff₀ hq).2 (by linarith)
  have hdist : dist d (0:ℝ) = d := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hd]
  have hb := log_le_envelope (0:ℝ) d Real.pi_pos
    (show 0 < dist d (0:ℝ) by rwa [hdist])
  rw [hdist] at hb
  rw [he,Real.log_mul (by positivity) (by positivity)]
  calc
    _ ≤ ENNReal.ofReal (3*Real.log (1/q)+Real.log (Real.pi/d)) :=
      ENNReal.ofReal_le_ofReal (by gcongr)
    _ ≤ ENNReal.ofReal (3*Real.log (1/q)) +
        ENNReal.ofReal (Real.log (Real.pi/d)) := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

/-! Integrated interface: the bound consumes only a linear ball-mass
estimate, precisely the hypothesis supplied by HallAngularMeasure.
We integrate extended envelopes, not Real.log at the singular point. -/

open MeasureTheory Metric

noncomputable def outerEnvelope (A b : ℝ) : ℝ≥0∞ :=
  logEnvelope (0:ℝ) (2*A) b +
    ENNReal.ofReal (A*poisson A (dist b (0:ℝ)))

noncomputable def innerEnvelope (q b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (3*Real.log (1/q)) + logEnvelope (0:ℝ) Real.pi b

theorem outerEnvelope_majorizes {A b : ℝ} (hA : 0 < A)
    (hb : 0 < b) :
    ENNReal.ofReal ((1/2:ℝ)*Real.log (1+A^2/b^2)) ≤
      outerEnvelope A b := by
  have he : dist b (0:ℝ) = b := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hb]
  rw [outerEnvelope,he]
  exact outer_log_le_envelope hA hb

/-- Integrated singular outer majorant, with a uniform linear bound
in A and no condition on the number or placement of atoms. -/
theorem outerEnvelope_integral (μ : Measure ℝ) {A lam : ℝ}
    (hA : 0 < A) (hlam : 0 ≤ lam)
    (hball : ∀ r : ℝ, 0 < r → μ (ball (0:ℝ) r) ≤ ENNReal.ofReal (lam*r)) :
    (∫⁻ b, outerEnvelope A b ∂μ) ≤ ENNReal.ofReal (16*lam*A) := by
  have hm : Measurable (logEnvelope (0:ℝ) (2*A)) := by
    unfold logEnvelope
    exact Measurable.tsum (fun n => measurable_const.indicator measurableSet_ball)
  have hp : Measurable (fun b : ℝ => ENNReal.ofReal (poisson A (dist b 0))) := by
    unfold poisson
    fun_prop
  have hl := logEnvelope_lintegral_le μ (0:ℝ) (show 0 < 2*A by positivity) hlam hball
  have hP := poisson_lintegral_le μ (0:ℝ) hA hlam hball
  unfold outerEnvelope
  rw [lintegral_add_left hm]
  simp_rw [ENNReal.ofReal_mul hA.le,lintegral_const_mul _ hp]
  calc
    _ ≤ ENNReal.ofReal (4*lam*(2*A)) +
        ENNReal.ofReal A * ENNReal.ofReal (8*lam) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)

/-- Integrated inner majorant, with the fixed logarithm envelope
charged to log(1/q) through q≤1/2. -/
theorem innerEnvelope_integral (μ : Measure ℝ) {q lam : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1/2) (hlam : 0 ≤ lam)
    (hball : ∀ r : ℝ, 0 < r → μ (ball (0:ℝ) r) ≤ ENNReal.ofReal (lam*r))
    (hmass : μ Set.univ ≤ ENNReal.ofReal (2*Real.pi)) :
    (∫⁻ b, innerEnvelope q b ∂μ) ≤
      ENNReal.ofReal ((6*Real.pi+4*lam*Real.pi/Real.log 2)*Real.log (1/q)) := by
  have h2 : 2 ≤ 1/q := (le_div_iff₀ hq).2 (by linarith)
  have hlog : Real.log 2 ≤ Real.log (1/q) :=
    Real.log_le_log (by norm_num) h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcost : 0 ≤ Real.log (1/q) := hlog2.le.trans hlog
  have hJ := logEnvelope_lintegral_le μ (0:ℝ) Real.pi_pos hlam hball
  unfold innerEnvelope
  rw [lintegral_add_left measurable_const,lintegral_const]
  calc
    _ ≤ ENNReal.ofReal (3*Real.log (1/q))*ENNReal.ofReal (2*Real.pi) +
        ENNReal.ofReal (4*lam*Real.pi) := by gcongr
    _ = ENNReal.ofReal (3*Real.log (1/q)*(2*Real.pi)+4*lam*Real.pi) := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hr : 1 ≤ Real.log (1/q)/Real.log 2 :=
        (le_div_iff₀ hlog2).2 (by simpa using hlog)
      have hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*lam*Real.pi by positivity)
      calc
        _ ≤ 3*Real.log (1/q)*(2*Real.pi)+
            (4*lam*Real.pi)*(Real.log (1/q)/Real.log 2) := by linarith
        _ = _ := by ring

end Erdos514.HallSingularScale

#print axioms Erdos514.HallSingularScale.outer_log_near
#print axioms Erdos514.HallSingularScale.outer_log_far
#print axioms Erdos514.HallSingularScale.outer_log_le_envelope
#print axioms Erdos514.HallSingularScale.inner_constant_le_cost
#print axioms Erdos514.HallSingularScale.inner_log_le_envelope

#print axioms Erdos514.HallSingularScale.outerEnvelope_majorizes
#print axioms Erdos514.HallSingularScale.outerEnvelope_integral
#print axioms Erdos514.HallSingularScale.innerEnvelope_integral
