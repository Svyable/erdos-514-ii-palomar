module

public import Mathlib
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! Smooth potential and radial Cauchy--Schwarz for short ascent.
The bounded potential replaces the first/last annulus crossing argument.
See research/ShortAscentSmoothPotential.md (PR #60). The scalar variable
s is the squared complex radius; all inequalities are nonsharp. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Erdos514.ShortAscent

noncomputable def smoothPotential (K s : ℝ) : ℝ :=
  (Real.log (1+s) - Real.log (1+s/K))/2

noncomputable def smoothDensity (K s : ℝ) : ℝ :=
  K / ((K+s)*Real.sqrt (1+s))

/-- The scalar derivative of the bounded smooth potential. -/
theorem hasDerivAt_smoothPotential {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    HasDerivAt (smoothPotential K) ((K-1)/(2*(1+s)*(K+s))) s := by
  have h1 : 0 < 1+s := by linarith
  have h2 : 0 < 1+s/K := by positivity
  have hA' : HasDerivAt (fun t : ℝ => 1+t) 1 s := by
    exact (hasDerivAt_id s).const_add (1 : ℝ)
  have hB' : HasDerivAt (fun t : ℝ => 1+t/K) (1/K) s := by
    simpa [one_div] using ((hasDerivAt_id s).div_const K).const_add (1 : ℝ)
  have hA : HasDerivAt (fun t : ℝ => Real.log (1+t)) (1+s)⁻¹ s := by
    simpa only [one_div] using hA'.log h1.ne'
  have hB : HasDerivAt (fun t : ℝ => Real.log (1+t/K)) ((1+s/K)⁻¹/K) s := by
    simpa [div_eq_mul_inv, mul_comm] using hB'.log h2.ne'
  have h := (hA.sub hB).div_const 2
  convert h using 1
  · rfl
  · have h3 : K+s ≠ 0 := by positivity
    field_simp
    <;> ring

/-- The derivative of the potential times the derivative factor
2 sqrt(s) is bounded by the smooth density. This is the scalar
chain-rule estimate after |d|z|²/dt| ≤ 2 |z| |z'|. -/
theorem potential_derivative_density {K s : ℝ} (hK : 1 ≤ K) (hs : 0 ≤ s) :
    2*Real.sqrt s*((K-1)/(2*(1+s)*(K+s))) ≤ smoothDensity K s := by
  have hKp : 0 < K := by linarith
  have h1 : 0 < 1+s := by positivity
  have h2 : 0 < K+s := by positivity
  have h3 : 0 < Real.sqrt (1+s) := Real.sqrt_pos.2 h1
  have hroot : Real.sqrt s ≤ Real.sqrt (1+s) := Real.sqrt_le_sqrt (by linarith)
  have hprod : (K-1)*Real.sqrt s ≤ K*Real.sqrt (1+s) :=
    (mul_le_mul_of_nonneg_left hroot (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h3.le)
  unfold smoothDensity
  have he : 2*Real.sqrt s*((K-1)/(2*(1+s)*(K+s))) =
      ((K-1)*Real.sqrt s)/((1+s)*(K+s)) := by
    field_simp
    <;> ring
  rw [he, div_le_div_iff₀ (mul_pos h1 h2) (mul_pos h2 h3)]
  have hsq := Real.sq_sqrt h1.le
  have hh := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg (1+s))
  have hh' : (K-1)*Real.sqrt s*Real.sqrt (1+s) ≤ K*(1+s) := by
    nlinarith [hh, hsq]
  nlinarith [mul_le_mul_of_nonneg_right hh' h2.le]

/-- On the radius-sqrt(K) disk, the smooth density is uniformly
bounded below. This turns one weighted radial length bound into an
ordinary length bound without a second exceptional set. -/
theorem density_lower_on_disk {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s)
    (hsk : s ≤ K) :
    1/(2*Real.sqrt (1+K)) ≤ smoothDensity K s := by
  have h1 : 0 < Real.sqrt (1+s) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt (1+K) := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < K+s := by linarith
  unfold smoothDensity
  apply (div_le_div_iff₀ (by positivity) (mul_pos h3 h1)).2
  have hsqrt := Real.sqrt_le_sqrt (show 1+s ≤ 1+K by linarith)
  calc
    1*((K+s)*Real.sqrt (1+s)) = (K+s)*Real.sqrt (1+s) := one_mul _
    _ ≤ (2*K)*Real.sqrt (1+K) :=
      mul_le_mul (by linarith) hsqrt h1.le (by positivity)
    _ = K*(2*Real.sqrt (1+K)) := by ring

/-- Square-density estimates for the two radial parts of its area
integral. They give integrable global majorants. -/
theorem density_sq_inner {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    smoothDensity K s ^ 2 ≤ 1/(1+s) := by
  have h1 : 0 < 1+s := by positivity
  have h2 : 0 < K+s := by positivity
  unfold smoothDensity
  rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
  apply (div_le_div_iff₀ (by positivity) h1).2
  have hsq : K^2 ≤ (K+s)^2 := pow_le_pow_left₀ hK.le (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_right hsq h1.le]

theorem density_sq_outer {K s : ℝ} (hK : 0 < K) (hs : 0 < s) :
    smoothDensity K s ^ 2 ≤ K^2/s^3 := by
  have h1 : 0 < 1+s := by positivity
  have h2 : 0 < K+s := by positivity
  unfold smoothDensity
  rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hsq : s^2 ≤ (K+s)^2 := pow_le_pow_left₀ hs.le (by linarith) 2
  have hden : s^3 ≤ (K+s)^2*(1+s) := by
    calc
      s^3 = s^2*s := by ring
      _ ≤ (K+s)^2*(1+s) :=
        mul_le_mul hsq (by linarith) hs.le (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg K)]

/-- Crossing from an image of squared radius at most S to squared
radius at least K increases the potential by at least log(K)/4
once K is large enough. No first or last hitting time is needed. -/
theorem smoothPotential_gain_of_start_le {K s t S : ℝ} (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hsS : s ≤ S) (ht : K ≤ t)
    (hlarge : 2 * (Real.log 2 + Real.log (1+S)) ≤ Real.log K) :
    Real.log K/4 ≤ smoothPotential K t - smoothPotential K s := by
  have hKp : 0 < K := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hupper : smoothPotential K s ≤ Real.log (1+S)/2 := by
    unfold smoothPotential
    have ha := Real.log_le_log (show 0<1+s by positivity)
      (show 1+s ≤ 1+S by linarith)
    have hb := Real.log_nonneg (show 1 ≤ 1+s/K by
      have := div_nonneg hs hKp.le
      linarith)
    linarith
  have hratio : K/2 ≤ (1+t)/(1+t/K) := by
    apply (le_div_iff₀ (by positivity)).2
    have he : K/2*(1+t/K) = (K+t)/2 := by
      field_simp
      <;> ring
    rw [he]
    linarith
  have hlog := Real.log_le_log (show 0<K/2 by positivity) hratio
  rw [Real.log_div hKp.ne' (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by positivity : 1+t ≠ 0) (by positivity : 1+t/K ≠ 0)] at hlog
  have hl : smoothPotential K t ≥ (Real.log K-Real.log 2)/2 := by
    unfold smoothPotential
    linarith
  linarith

/-- Fixed small-radius specialization used by the central circle. -/
theorem smoothPotential_gain {K s t : ℝ} (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (ht : K ≤ t)
    (hlarge : 2*Real.log 10 ≤ Real.log K) :
    Real.log K/4 ≤ smoothPotential K t - smoothPotential K s := by
  apply smoothPotential_gain_of_start_le hK hs hs4 ht
  have hten : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num only [show (1:ℝ) + 4 = 5 by norm_num]
  rwa [← hten]

/-- Cauchy--Schwarz in a form allowing infinite nonnegative integrals.
It applies to radial speed with no integrability hypothesis. -/
theorem lintegral_sq_le_mass_mul_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (v : X → ℝ≥0∞) (hv : AEMeasurable v μ) :
    (∫⁻ x, v x ∂μ)^2 ≤ μ univ * (∫⁻ x, (v x)^2 ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hv (aemeasurable_const : AEMeasurable (fun _ : X => (1:ℝ≥0∞)) μ)
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const,
    one_mul] at h
  have hpow : ∀ a : ℝ≥0∞, (a^(1/2:ℝ))^2 = a := by
    intro a
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  calc
    (∫⁻ x, v x ∂μ)^2 ≤
        (((∫⁻ x, v x^2 ∂μ)^(1/2:ℝ)) * (μ univ)^(1/2:ℝ))^2 := by
      gcongr
    _ = μ univ * (∫⁻ x, v x^2 ∂μ) := by
      rw [mul_pow, hpow, hpow, mul_comm]

/-- Smooth density is nonnegative on all squared radii. -/
theorem smoothDensity_nonneg {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    0 ≤ smoothDensity K s := by
  unfold smoothDensity
  positivity

/-- Actual complex-curve chain rule, valid also when the curve goes
through zero. Use the squared norm derivative in the real inner product
space underlying the complex plane, not the derivative of the norm. -/
theorem smoothPotential_deriv_bound {p : ℝ → ℂ} {v : ℂ} {t K : ℝ}
    (hK : 1 ≤ K) (hp : HasDerivAt p v t) :
    ∃ D : ℝ, HasDerivAt (fun r => smoothPotential K (‖p r‖^2)) D t ∧
      |D| ≤ smoothDensity K (‖p t‖^2)*‖v‖ := by
  let s := ‖p t‖^2
  let c := (K-1)/(2*(1+s)*(K+s))
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hKp : 0 < K := by linarith
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (sub_nonneg.mpr hK) (by positivity)
  have hd := (hasDerivAt_smoothPotential hKp hs).comp t hp.norm_sq
  refine ⟨c * (2 * Inner.inner ℝ (p t) v), ?_, ?_⟩
  · simpa [s, c, Function.comp_def] using hd
  · have hinner := abs_real_inner_le_norm (p t) v
    have hroot : Real.sqrt s = ‖p t‖ := by
      dsimp [s]
      exact Real.sqrt_sq (norm_nonneg _)
    rw [abs_mul,abs_of_nonneg hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      c*(2*|Inner.inner ℝ (p t) v|) ≤ c*(2*(‖p t‖*‖v‖)) := by gcongr
      _ = (2*Real.sqrt s*c)*‖v‖ := by rw [hroot]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (potential_derivative_density hK hs) (norm_nonneg _)

/-- Finite-interval FTC crossing estimate. This is the key link from
a single weighted radial length budget to the absence of excursions.
The curve need only be differentiable on the open segment. -/
theorem weighted_crossing_of_start_le {p : ℝ → ℂ} {a b K S : ℝ}
    (hab : a ≤ b) (hK : 1 ≤ K)
    (hc : ContinuousOn p (Icc a b))
    (hd : DifferentiableOn ℝ p (Ioo a b))
    (hstart : ‖p a‖^2 ≤ S) (hfinish : K ≤ ‖p b‖^2)
    (hlarge : 2 * (Real.log 2 + Real.log (1+S)) ≤ Real.log K)
    (hi : IntervalIntegrable (fun r => smoothDensity K (‖p r‖^2)*‖deriv p r‖)
      volume a b) :
    Real.log K/4 ≤ ∫ r in a..b, smoothDensity K (‖p r‖^2)*‖deriv p r‖ := by
  let P : ℝ → ℝ := fun r => smoothPotential K (‖p r‖^2)
  have hKp : 0 < K := by linarith
  have hP : ContinuousOn P (Icc a b) := by
    unfold P smoothPotential
    apply ContinuousOn.div_const
    apply ContinuousOn.sub
    · exact (continuousOn_const.add (hc.norm.pow 2)).log
        (fun r _ => ne_of_gt (show 0 < 1 + ‖p r‖^2 by positivity))
    · exact (continuousOn_const.add ((hc.norm.pow 2).div_const K)).log
        (fun r _ => ne_of_gt (show 0 < 1 + ‖p r‖^2 / K by positivity))
  have hD (r : ℝ) (hr : r ∈ Ioo a b) :
      ∃ d : ℝ, HasDerivAt P d r ∧
        |d| ≤ smoothDensity K (‖p r‖^2)*‖deriv p r‖ := by
    exact smoothPotential_deriv_bound hK
      ((hd r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hdP : DifferentiableOn ℝ P (Ioo a b) := by
    intro r hr
    obtain ⟨d,hd,_⟩ := hD r hr
    exact hd.differentiableAt.differentiableWithinAt
  have hbound : ∀ᵐ r ∂volume, r ∈ Ioo a b →
      ‖deriv P r‖ ≤ smoothDensity K (‖p r‖^2)*‖deriv p r‖ := by
    apply ae_of_all
    intro r hr
    obtain ⟨d,hd,hle⟩ := hD r hr
    rw [hd.deriv,Real.norm_eq_abs]
    exact hle
  have hFTC := norm_sub_le_integral_of_norm_deriv_le_of_le hab hP hdP hbound hi
  have hgain := smoothPotential_gain_of_start_le hK (sq_nonneg ‖p a‖) hstart hfinish hlarge
  exact hgain.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs,P] using hFTC))

/-- Fixed small-radius specialization for the central circle. -/
theorem weighted_crossing {p : ℝ → ℂ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 1 ≤ K)
    (hc : ContinuousOn p (Icc a b))
    (hd : DifferentiableOn ℝ p (Ioo a b))
    (hstart : ‖p a‖^2 ≤ 4) (hfinish : K ≤ ‖p b‖^2)
    (hlarge : 2*Real.log 10 ≤ Real.log K)
    (hi : IntervalIntegrable (fun r => smoothDensity K (‖p r‖^2)*‖deriv p r‖)
      volume a b) :
    Real.log K/4 ≤ ∫ r in a..b, smoothDensity K (‖p r‖^2)*‖deriv p r‖ := by
  apply weighted_crossing_of_start_le hab hK hc hd hstart hfinish
  · have hten : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10:ℝ) = 2*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    norm_num only [show (1:ℝ) + 4 = 5 by norm_num]
    rwa [← hten]
  · exact hi

end Erdos514.ShortAscent
