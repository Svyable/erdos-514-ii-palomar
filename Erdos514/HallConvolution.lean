module

public import Mathlib

/-! Dyadic ball majorants for the Poisson-type kernel. The measure
may be atomic. The same integral estimate applies to angular Haar
measure and hence to integrable Green-kernel majorants. -/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Erdos514.HallConvolution

noncomputable def poisson (x d : ℝ) : ℝ := x/(x^2+d^2)

noncomputable def radius (x : ℝ) (n : ℕ) : ℝ := (2:ℝ)^n*x

noncomputable def weight (x : ℝ) (n : ℕ) : ℝ := 4/((2:ℝ)^n)^2/x

theorem radius_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < radius x n := by
  unfold radius
  positivity

theorem weight_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ weight x n := by
  unfold weight
  positivity

theorem weight_mul_radius {x : ℝ} (hx : 0 < x) (n : ℕ) :
    weight x n * radius x n = 4*((2:ℝ)⁻¹)^n := by
  unfold weight radius
  rw [inv_pow]
  have hp : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  <;> ring

/-- At any distance one dyadic ball gives a term which majorizes the
Poisson kernel. The factor four accommodates the outermost shell. -/
theorem exists_poisson_dyadic {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) :
    ∃ n : ℕ, d < radius x n ∧ poisson x d ≤ weight x n := by
  by_cases hdx : d < x
  · refine ⟨0, by simpa [radius] using hdx, ?_⟩
    unfold poisson weight
    simp only [pow_zero, one_pow, div_one]
    have hden : 0 < x^2+d^2 := by positivity
    apply (div_le_iff₀ hden).2
    have heq : (4/x)*(x^2+d^2) = 4*x+4*d^2/x := by
      field_simp
      <;> ring
    rw [heq]
    have hnon : 0 ≤ 4*d^2/x := by positivity
    linarith
  · have hratio : 1 ≤ d/x := (le_div_iff₀ hx).2 (by simpa using le_of_not_gt hdx)
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio (show (1:ℝ)<2 by norm_num)
    have hdn : (2:ℝ)^n*x ≤ d := (le_div_iff₀ hx).1 hn
    have hdn' : d < (2:ℝ)^(n+1)*x := (div_lt_iff₀ hx).1 hn'
    refine ⟨n+1, hdn', ?_⟩
    have hp : 0 < (2:ℝ)^n := by positivity
    have hs : ((2:ℝ)^n*x)^2 ≤ d^2 :=
      pow_le_pow_left₀ (by positivity) hdn 2
    have hden : 0 < x^2+d^2 := by positivity
    unfold poisson weight
    rw [show (2:ℝ)^(n+1) = (2:ℝ)^n*2 from pow_succ _ _]
    have heq : 4 / ((2:ℝ)^n*2)^2 / x = 1 / ((2:ℝ)^n)^2 / x := by
      field_simp
      <;> ring
    rw [heq]
    have hpden : 0 < ((2:ℝ)^n)^2*x^2 := by positivity
    have hle : ((2:ℝ)^n)^2*x^2 ≤ x^2+d^2 := by
      calc
        ((2:ℝ)^n)^2*x^2 = ((2:ℝ)^n*x)^2 := by ring
        _ ≤ d^2 := hs
        _ ≤ x^2+d^2 := by linarith [sq_nonneg x]
    calc
      x/(x^2+d^2) ≤ x/(((2:ℝ)^n)^2*x^2) :=
        div_le_div_of_nonneg_left hx.le hpden hle
      _ = 1/((2:ℝ)^n)^2/x := by field_simp <;> ring

/-- Pointwise comparison to the sum of weighted indicators. -/
theorem poisson_le_dyadic_sum {X : Type*} [MetricSpace X]
    (a b : X) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (poisson x (dist b a)) ≤
      ∑' n : ℕ, (ball a (radius x n)).indicator
        (fun _ : X => ENNReal.ofReal (weight x n)) b := by
  obtain ⟨n, hn, hp⟩ := exists_poisson_dyadic hx (show 0 ≤ dist b a from dist_nonneg)
  have hmem : b ∈ ball a (radius x n) := hn
  calc
    ENNReal.ofReal (poisson x (dist b a)) ≤ ENNReal.ofReal (weight x n) :=
      ENNReal.ofReal_le_ofReal hp
    _ = (ball a (radius x n)).indicator (fun _ : X => ENNReal.ofReal (weight x n)) b :=
      (indicator_of_mem hmem (fun _ : X => ENNReal.ofReal (weight x n))).symm
    _ ≤ _ := ENNReal.le_tsum (f := fun k : ℕ =>
      (ball a (radius x k)).indicator (fun _ : X => ENNReal.ofReal (weight x k)) b) n

/-- Poisson convolution bounded by the centered ball density. A bound
on all positive radii suffices; for a compact circle, radii beyond its
diameter are controlled by the total mass. -/
theorem poisson_lintegral_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    (a : X) {x lam : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam)
    (hball : ∀ r : ℝ, 0 < r → ν (ball a r) ≤ ENNReal.ofReal (lam*r)) :
    (∫⁻ b, ENNReal.ofReal (poisson x (dist b a)) ∂ν) ≤ ENNReal.ofReal (8*lam) := by
  let f (n : ℕ) : X → ℝ≥0∞ := (ball a (radius x n)).indicator
      (fun _ => ENNReal.ofReal (weight x n))
  have hmeas (n : ℕ) : Measurable (f n) :=
    measurable_const.indicator measurableSet_ball
  have hterm (n : ℕ) :
      (∫⁻ b, f n b ∂ν) ≤ ENNReal.ofReal (4*lam) * (2⁻¹:ℝ≥0∞)^n := by
    dsimp [f]
    rw [lintegral_indicator_const measurableSet_ball]
    calc
      ENNReal.ofReal (weight x n) * ν (ball a (radius x n)) ≤
          ENNReal.ofReal (weight x n) * ENNReal.ofReal (lam*radius x n) :=
        by gcongr; exact hball _ (radius_pos hx n)
      _ = ENNReal.ofReal (weight x n * (lam*radius x n)) := by
        rw [ENNReal.ofReal_mul (weight_nonneg hx n)]
      _ = ENNReal.ofReal ((4*lam)*((2:ℝ)⁻¹)^n) := by
        congr 1
        rw [show weight x n * (lam*radius x n) =
            lam*(weight x n*radius x n) by ring, weight_mul_radius hx n]
        ring
      _ = ENNReal.ofReal (4*lam) * (2⁻¹:ℝ≥0∞)^n := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
        norm_num
  calc
    (∫⁻ b, ENNReal.ofReal (poisson x (dist b a)) ∂ν) ≤
        ∫⁻ b, ∑' n : ℕ, f n b ∂ν :=
      lintegral_mono (fun b => poisson_le_dyadic_sum a b hx)
    _ = ∑' n : ℕ, ∫⁻ b, f n b ∂ν := by
      rw [lintegral_tsum (fun n => (hmeas n).aemeasurable)]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (4*lam) * (2⁻¹:ℝ≥0∞)^n :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (8*lam) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ← show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Shrinking balls give an integrable envelope for the positive
logarithmic singularity. At the center the series is infinite, so
there is no reliance on the junk value of Real.log 0. -/
noncomputable def logEnvelope {X : Type*} [MetricSpace X]
    (a : X) (A : ℝ) (b : X) : ℝ≥0∞ :=
  ∑' n : ℕ, (ball a (2*A*((2:ℝ)⁻¹)^n)).indicator (fun _ : X => 1) b

theorem log_le_envelope {X : Type*} [MetricSpace X]
    (a b : X) {A : ℝ} (hA : 0 < A) (hd : 0 < dist b a) :
    ENNReal.ofReal (Real.log (A/dist b a)) ≤ logEnvelope a A b := by
  by_cases h : A ≤ dist b a
  · have hl := Real.log_nonpos (by positivity : 0 ≤ A/dist b a)
        ((div_le_iff₀ hd).2 (by simpa using h))
    rw [ENNReal.ofReal_eq_zero.mpr hl]
    exact bot_le
  · have hratio : 1 ≤ A/dist b a := (le_div_iff₀ hd).2 (by
      simpa using (le_of_lt (lt_of_not_ge h)))
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio (show (1:ℝ)<2 by norm_num)
    have hl : Real.log (A/dist b a) ≤ (n:ℝ)+1 := by
      calc
        Real.log (A/dist b a) ≤ Real.log ((2:ℝ)^(n+1)) :=
          Real.log_le_log (by positivity) hn'.le
        _ = ((n:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (n:ℝ)+1 := by
          have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
          nlinarith [show (0:ℝ) ≤ n by positivity]
    have hm (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        b ∈ ball a (2*A*((2:ℝ)⁻¹)^k) := by
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hpow : (2:ℝ)^k ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hkn
      have hkd : (2:ℝ)^k*dist b a ≤ A :=
        (mul_le_mul_of_nonneg_right hpow hd.le).trans ((le_div_iff₀ hd).1 hn)
      have hp : 0 < (2:ℝ)^k := by positivity
      rw [mem_ball, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hp]
      nlinarith
    have hsum : (∑ k ∈ Finset.range (n+1),
        (ball a (2*A*((2:ℝ)⁻¹)^k)).indicator (fun _ : X => (1:ℝ≥0∞)) b) =
        (n+1 : ℕ) := by
      calc
        _ = ∑ _k ∈ Finset.range (n+1), (1:ℝ≥0∞) :=
          Finset.sum_congr rfl (fun k hk => indicator_of_mem (hm k hk) _)
        _ = _ := by simp
    calc
      ENNReal.ofReal (Real.log (A/dist b a)) ≤ ENNReal.ofReal ((n:ℝ)+1) :=
        ENNReal.ofReal_le_ofReal hl
      _ = (n+1 : ℕ) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one]
        simp
      _ ≤ logEnvelope a A b := by
        rw [← hsum]
        exact ENNReal.sum_le_tsum _

theorem logEnvelope_lintegral_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (a : X) {A lam : ℝ} (hA : 0 < A) (hlam : 0 ≤ lam)
    (hball : ∀ r : ℝ, 0 < r → μ (ball a r) ≤ ENNReal.ofReal (lam*r)) :
    (∫⁻ b, logEnvelope a A b ∂μ) ≤ ENNReal.ofReal (4*lam*A) := by
  unfold logEnvelope
  rw [lintegral_tsum (fun n => (measurable_const.indicator measurableSet_ball).aemeasurable)]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2*lam*A)*(2⁻¹:ℝ≥0∞)^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [lintegral_indicator_const measurableSet_ball, one_mul]
      refine (hball _ (by positivity)).trans ?_
      rw [show lam*(2*A*((2:ℝ)⁻¹)^n) = (2*lam*A)*((2:ℝ)⁻¹)^n by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ← show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end Erdos514.HallConvolution
