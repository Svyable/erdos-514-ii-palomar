module

public import DirectProof

/-!
# Generalized alternating-exponential construction

Lift the verified explicit construction to a coefficient schedule satisfying
the lower recurrence inequality. Keep the original proof as a regression
baseline; reuse its radius, parity, path geometry and polynomial lemmas.
-/

@[expose] public section

open Filter Set Finset Polynomial Bornology Asymptotics
open scoped Topology BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.PrescribedComparison

open DirectConstruction (sign radius peak norm_peak tailBound tailBound_nonneg OnBarrier
  large_barrier_index arbitrarily_small_on_path real_coe_cobounded one_bigO_polynomial
  IsUniversalPowerCounterexample PrescribedComparisonGoal)

/-- A schedule may grow faster than the fixed explicit recurrence. -/
class CoefficientSchedule where
  value : ℕ → ℕ
  lower : ∀ n : ℕ, 2 * (n + 1) * (n + 2) * (value n + (n + 1)) ≤ value (n + 1)

section Schedule
variable [CoefficientSchedule]

def coefficient (n : ℕ) : ℕ := CoefficientSchedule.value n

theorem coefficient_lower (n : ℕ) :
    2 * (n + 1) * (n + 2) * (coefficient n + (n + 1)) ≤ coefficient (n + 1) :=
  CoefficientSchedule.lower n

noncomputable def term (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((coefficient (n + 1) : ℂ) *
    (sign n * z - ((n : ℂ) + 3 / 2)))

noncomputable def counterexample (z : ℂ) : ℂ := ∑' n : ℕ, term n z

theorem coefficient_ge (n : ℕ) : 2 * (n + 1) ≤ coefficient (n + 1) := by
  apply le_trans _ (coefficient_lower n)
  have hp : 0 < (n + 2) * (coefficient n + (n + 1)) := by positivity
  have h : 1 ≤ (n + 2) * (coefficient n + (n + 1)) := by omega
  calc
    2 * (n + 1) = (2 * (n + 1)) * 1 := by simp
    _ ≤ (2 * (n + 1)) * ((n + 2) * (coefficient n + (n + 1))) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem coefficient_step (n : ℕ) : coefficient n ≤ coefficient (n + 1) := by
  apply le_trans _ (coefficient_lower n)
  have hp : 0 < 2 * (n + 1) * (n + 2) := by positivity
  have h : 1 ≤ 2 * (n + 1) * (n + 2) := by omega
  calc
    coefficient n ≤ coefficient n + (n + 1) := by omega
    _ = 1 * (coefficient n + (n + 1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem coefficient_monotone : Monotone coefficient :=
  monotone_nat_of_le_succ coefficient_step

/-- Norm formula, using a real-valued sign in the exponent. -/
theorem norm_term (n : ℕ) (z : ℂ) :
    ‖term n z‖ =
      Real.exp ((coefficient (n + 1) : ℝ) *
        ((if n % 2 = 0 then z.re else -z.re) - ((n : ℝ) + 3 / 2))) := by
  by_cases h : n % 2 = 0 <;>
    norm_num [term, sign, h, Complex.norm_exp, Complex.mul_re, Complex.div_re]

/-- Uniform positive majorant on a disk of radius R. -/
noncomputable def majorant (R : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((coefficient (n + 1) : ℝ) * (R - ((n : ℝ) + 3 / 2)))

theorem norm_term_le_majorant {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖term n z‖ ≤ majorant R n := by
  rw [norm_term, majorant, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := abs_le.mp (Complex.abs_re_le_norm z)
  split <;> linarith

theorem majorant_tail {R : ℝ} {n : ℕ} (h : R ≤ (n : ℝ) + 1) :
    majorant R n ≤ Real.exp (-(n : ℝ) - 1) := by
  rw [majorant, Real.exp_le_exp]
  have hc : 2 * ((n : ℝ) + 1) ≤ (coefficient (n + 1) : ℝ) := by
    exact_mod_cast coefficient_ge n
  calc
    (coefficient (n + 1) : ℝ) * (R - ((n : ℝ) + 3 / 2))
        ≤ (coefficient (n + 1) : ℝ) * (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ -(n : ℝ) - 1 := by linarith

theorem summable_majorant (R : ℝ) : Summable (majorant R) := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  apply (summable_nat_add_iff N).mp
  refine Real.summable_exp_neg_nat.of_nonneg_of_le (fun i => by unfold majorant; positivity) ?_
  intro i
  have hcast : (N : ℝ) ≤ ((i + N : ℕ) : ℝ) := by exact_mod_cast (show N ≤ i + N by omega)
  apply (majorant_tail (by linarith [hN.trans hcast] : R ≤ ((i + N : ℕ) : ℝ) + 1)).trans
  apply Real.exp_le_exp.mpr
  push_cast
  linarith [show (0 : ℝ) ≤ N by positivity]

theorem summable_terms (z : ℂ) : Summable (fun n => term n z) :=
  (summable_majorant ‖z‖).of_norm_bounded (norm_term_le_majorant le_rfl)

theorem summable_norm_terms (z : ℂ) : Summable (fun n => ‖term n z‖) :=
  (summable_majorant ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_term_le_majorant le_rfl)

theorem differentiable_term (n : ℕ) : Differentiable ℂ (term n) := by
  unfold term
  fun_prop

/-- The series defines an entire function, without any existence hypothesis. -/
theorem differentiable_counterexample : Differentiable ℂ counterexample := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_right, R]
  have hd : DifferentiableOn ℂ counterexample (Metric.ball (0 : ℂ) R) := by
    unfold counterexample
    apply Complex.differentiableOn_tsum_of_summable_norm (summable_majorant R)
      (fun i => (differentiable_term i).differentiableOn) Metric.isOpen_ball
    intro i w hw
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact norm_term_le_majorant hw'.le i
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-- A finite constant suffices for the axis obstruction; no geometric-sum
evaluation is needed for the path theorem. -/
noncomputable def axisBound : ℝ := ∑' n : ℕ, majorant 0 n

theorem axisBound_nonneg : 0 ≤ axisBound := by
  unfold axisBound
  exact tsum_nonneg (fun _ => by unfold majorant; positivity)

theorem norm_counterexample_axis {z : ℂ} (hz : z.re = 0) :
    ‖counterexample z‖ ≤ axisBound := by
  unfold counterexample axisBound
  apply tsum_of_norm_bounded (summable_majorant 0).hasSum
  intro n
  rw [norm_term, majorant, hz]
  simp

theorem le_maxModulus_counterexample {z : ℂ} {r : ℝ} (hz : ‖z‖ = r) :
    ‖counterexample z‖ ≤ maxModulus counterexample r := by
  unfold maxModulus
  have hb : BddAbove (Set.range (fun w : {w : ℂ // ‖w‖ = r} => ‖counterexample w‖)) := by
    refine ⟨∑' i, majorant r i, ?_⟩
    rintro _ ⟨w, rfl⟩
    unfold counterexample
    exact tsum_of_norm_bounded (summable_majorant r).hasSum
      (norm_term_le_majorant w.property.le)
  exact le_ciSup hb ⟨z, hz⟩

theorem term_real_re (n : ℕ) (x : ℝ) :
    (term n (x : ℂ)).re = ‖term n (x : ℂ)‖ := by
  by_cases h : n % 2 = 0 <;>
    norm_num [term, sign, h, Complex.exp_re, Complex.norm_exp,
      Complex.mul_im, Complex.div_im]

/-- Positive summands on the real line rule out cancellation. -/
theorem norm_term_le_counterexample_real (n : ℕ) (x : ℝ) :
    ‖term n (x : ℂ)‖ ≤ ‖counterexample (x : ℂ)‖ := by
  have hs : Summable (fun i => (term i (x : ℂ)).re) := by
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.summable (summable_terms (x : ℂ))
  have heq : (counterexample (x : ℂ)).re = ∑' i, (term i (x : ℂ)).re := by
    unfold counterexample
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.map_tsum (summable_terms (x : ℂ))
  calc
    ‖term n (x : ℂ)‖ = (term n (x : ℂ)).re := (term_real_re n x).symm
    _ ≤ ∑' i, (term i (x : ℂ)).re :=
      hs.le_tsum n (fun i _ => by rw [term_real_re]; exact norm_nonneg _)
    _ = (counterexample (x : ℂ)).re := heq.symm
    _ ≤ ‖counterexample (x : ℂ)‖ := Complex.re_le_norm _

theorem real_growth (x : ℝ) (hx : (3 / 2 : ℝ) ≤ x) :
    Real.exp (4 * (x - 3 / 2)) ≤ ‖counterexample (x : ℂ)‖ := by
  have hnat : 4 ≤ coefficient 1 := by
    have h := coefficient_lower 0
    norm_num at h
    omega
  have hc : (4 : ℝ) ≤ (coefficient 1 : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ Real.exp ((coefficient 1 : ℝ) * (x - 3 / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx))
    _ = ‖term 0 (x : ℂ)‖ := by rw [norm_term]; norm_num
    _ ≤ _ := norm_term_le_counterexample_real 0 x

theorem maxModulus_tendsto : Tendsto (maxModulus counterexample) atTop atTop := by
  refine tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨max 2 (b + 2), ?_⟩)
  intro r hr
  have hr₂ : 2 ≤ r := (le_max_left _ _).trans hr
  have hrb : b + 2 ≤ r := (le_max_right _ _).trans hr
  have hr₀ : 0 ≤ r := by linarith
  calc
    b ≤ 4 * (r - 3 / 2) + 1 := by linarith
    _ ≤ Real.exp (4 * (r - 3 / 2)) := Real.add_one_le_exp _
    _ ≤ ‖counterexample (r : ℂ)‖ := real_growth r (by linarith)
    _ ≤ maxModulus counterexample r :=
      le_maxModulus_counterexample (by simp [Complex.norm_real, abs_of_nonneg hr₀])

theorem peak_lower (n : ℕ) :
    Real.exp ((coefficient (n + 1) : ℝ) / 2) ≤
      maxModulus counterexample (radius n) := by
  calc
    Real.exp ((coefficient (n + 1) : ℝ) / 2) = ‖term n (peak n : ℂ)‖ := by
      rw [norm_term]
      by_cases h : n % 2 = 0 <;>
        simp [peak, radius, h] <;> ring_nf
    _ ≤ ‖counterexample (peak n : ℂ)‖ := norm_term_le_counterexample_real n (peak n)
    _ ≤ _ := le_maxModulus_counterexample (norm_peak n)

noncomputable def prefixBound (n : ℕ) : ℝ :=
  Real.exp ((coefficient n : ℝ) * radius n)

theorem prefixBound_one (n : ℕ) : 1 ≤ prefixBound n := by
  unfold prefixBound radius
  exact Real.one_le_exp (by positivity)

theorem prefix_term_bound {n i : ℕ} {z : ℂ} (hz : OnBarrier n z)
    (hi : i ≤ n) : ‖term i z‖ ≤ prefixBound n := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · apply (norm_term_le_majorant hz.1.le i).trans
    rw [majorant, prefixBound, Real.exp_le_exp]
    have hc : (coefficient (i + 1) : ℝ) ≤ (coefficient n : ℝ) := by
      exact_mod_cast coefficient_monotone (show i + 1 ≤ n by omega)
    calc
      (coefficient (i + 1) : ℝ) * (radius n - ((i : ℝ) + 3 / 2))
          ≤ (coefficient (i + 1) : ℝ) * radius n :=
            mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ i by positivity])
              (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by unfold radius; positivity)
  · subst i
    apply le_trans _ (prefixBound_one n)
    rw [norm_term, ← Real.exp_zero, Real.exp_le_exp]
    have hs := hz.2
    by_cases h : n % 2 = 0 <;> simp [h] at hs ⊢ <;>
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [show (0 : ℝ) ≤ n by positivity])

theorem tail_series_bound {n : ℕ} {z : ℂ} (hz : ‖z‖ = radius n) :
    ‖∑' i : ℕ, term (i + (n + 1)) z‖ ≤ tailBound := by
  unfold tailBound
  apply tsum_of_norm_bounded Real.summable_exp_neg_nat.hasSum
  intro i
  apply (norm_term_le_majorant hz.le (i + (n + 1))).trans
  have hR : radius n ≤ ((i + (n + 1) : ℕ) : ℝ) + 1 := by
    unfold radius
    push_cast
    linarith [show (0 : ℝ) ≤ i by positivity]
  apply (majorant_tail hR).trans
  rw [Real.exp_le_exp]
  push_cast
  linarith [show (0 : ℝ) ≤ n by positivity]

theorem barrier_upper {n : ℕ} {z : ℂ} (hz : OnBarrier n z) :
    ‖counterexample z‖ ≤ ((n : ℝ) + 1) * prefixBound n + tailBound := by
  have hprefix : ‖∑ i ∈ range (n + 1), term i z‖ ≤ ((n : ℝ) + 1) * prefixBound n := by
    calc
      ‖∑ i ∈ range (n + 1), term i z‖ ≤ ∑ i ∈ range (n + 1), ‖term i z‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ range (n + 1), prefixBound n :=
        Finset.sum_le_sum (fun i hi => prefix_term_bound hz (by
          have := Finset.mem_range.mp hi
          omega))
      _ = _ := by simp [nsmul_eq_mul]
  unfold counterexample
  rw [← (summable_terms z).sum_add_tsum_nat_add (n + 1)]
  exact (norm_add_le _ _).trans (add_le_add hprefix (tail_series_bound hz.1))

/-- The denominator is large enough to dominate the entire finite prefix and tail. -/
theorem barrier_small {n : ℕ} {z : ℂ} (hz : OnBarrier n z)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (he : 1 ≤ ε * ((n : ℝ) + 1))
    (hh : (n : ℝ) + 1 + tailBound <
      η * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2))) :
    ‖counterexample z‖ / maxModulus counterexample ‖z‖ ^ ε < η := by
  rw [hz.1]
  have hP : 0 < prefixBound n := by unfold prefixBound; positivity
  have hM : 0 < maxModulus counterexample (radius n) :=
    (Real.exp_pos _).trans_le (peak_lower n)
  have hc :
      2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((coefficient n : ℝ) + ((n : ℝ) + 1)) ≤
        (coefficient (n + 1) : ℝ) := by
    exact_mod_cast coefficient_lower n
  have hExp : (coefficient n : ℝ) * radius n + ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
      (coefficient (n + 1) : ℝ) / 2 * ε := by
    unfold radius
    calc
      _ = (((n : ℝ) + 2) * ((coefficient n : ℝ) + ((n : ℝ) + 1))) * 1 := by ring
      _ ≤ (((n : ℝ) + 2) * ((coefficient n : ℝ) + ((n : ℝ) + 1))) *
          (ε * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          ((coefficient n : ℝ) + ((n : ℝ) + 1))) / 2 * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) hε.le
  have haux : 1 + ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ Real.exp (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    simpa only [add_comm] using (Real.add_one_le_exp (((n : ℝ) + 1) * ((n : ℝ) + 2)))
  have hD : prefixBound n * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
      maxModulus counterexample (radius n) ^ ε := by
    calc
      _ ≤ prefixBound n * Real.exp (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left haux hP.le
      _ = Real.exp ((coefficient n : ℝ) * radius n +
          ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by rw [prefixBound, Real.exp_add]
      _ ≤ Real.exp ((coefficient (n + 1) : ℝ) / 2 * ε) :=
        Real.exp_le_exp.mpr hExp
      _ = Real.exp ((coefficient (n + 1) : ℝ) / 2) ^ ε := Real.exp_mul _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le (peak_lower n) hε.le
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hM ε)).2
  calc
    ‖counterexample z‖ ≤ ((n : ℝ) + 1) * prefixBound n + tailBound :=
      barrier_upper hz
    _ ≤ ((n : ℝ) + 1 + tailBound) * prefixBound n := by
      have ht := mul_nonneg tailBound_nonneg (sub_nonneg.mpr (prefixBound_one n))
      nlinarith
    _ < (η * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2))) * prefixBound n :=
      mul_lt_mul_of_pos_right hh hP
    _ = η * (prefixBound n * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hη.le

theorem barrier_small_of_large {n : ℕ} {z : ℂ} (hz : OnBarrier n z)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (he : 1 / ε ≤ (n : ℝ)) (ht : tailBound ≤ (n : ℝ))
    (hh : 3 / η ≤ (n : ℝ)) :
    ‖counterexample z‖ / maxModulus counterexample ‖z‖ ^ ε < η := by
  have he' : 1 ≤ ε * ((n : ℝ) + 1) := by
    have h := (div_le_iff₀ hε).mp he
    nlinarith
  have hh' : 3 ≤ η * ((n : ℝ) + 1) := by
    have h := (div_le_iff₀ hη).mp hh
    nlinarith
  apply barrier_small hz hε hη he'
  calc
    (n : ℝ) + 1 + tailBound ≤ 2 * ((n : ℝ) + 1) := by linarith
    _ < 3 * ((n : ℝ) + 2) := by linarith [show (0 : ℝ) ≤ n by positivity]
    _ ≤ (η * ((n : ℝ) + 1)) * ((n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hh' (by positivity)
    _ ≤ η * (1 + ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by nlinarith

theorem axis_small_eventually {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) :
    ∀ᶠ t in atTop, (γ t).re = 0 →
      ‖counterexample (γ t)‖ / maxModulus counterexample ‖γ t‖ ^ ε < η := by
  have hD : Tendsto (fun t => maxModulus counterexample ‖γ t‖ ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp (maxModulus_tendsto.comp hγ.2)
  filter_upwards [hD.eventually_gt_atTop (max 1 ((axisBound + 1) / η))] with t ht hz
  have hpos : 0 < maxModulus counterexample ‖γ t‖ ^ ε :=
    zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
  have h := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt ht)
  apply (div_lt_iff₀ hpos).2
  exact (norm_counterexample_axis hz).trans_lt (by nlinarith)

/-- Every escaping path has arbitrarily late points with an arbitrarily
small power-comparison quotient, for the explicit function itself. -/
theorem counterexample_small_ratio {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) {η : ℝ} (hη : 0 < η) :
    ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
      ‖counterexample (γ t)‖ / maxModulus counterexample ‖γ t‖ ^ ε < η := by
  apply arbitrarily_small_on_path (q := fun z =>
    ‖counterexample z‖ / maxModulus counterexample ‖z‖ ^ ε) hγ η
  · exact axis_small_eventually hε hη hγ
  · intro R
    obtain ⟨n, hp, hr, he, ht, hh⟩ := large_barrier_index R ε η 0 (by decide)
    refine ⟨radius n, hr, fun z hz hs => ?_⟩
    exact barrier_small_of_large ⟨hz, by simpa [hp] using hs⟩ hε hη he ht hh
  · intro R
    obtain ⟨n, hp, hr, he, ht, hh⟩ := large_barrier_index R ε η 1 (by decide)
    refine ⟨radius n, hr, fun z hz hs => ?_⟩
    exact barrier_small_of_large ⟨hz, by simpa [hp] using hs⟩ hε hη he ht hh

/-- Every polynomial is negligible compared to the witness on the real line. -/
theorem polynomial_littleO (p : ℂ[X]) :
    (fun x : ℝ => p.eval (x : ℂ)) =o[atTop]
      (fun x : ℝ => counterexample (x : ℂ)) := by
  have hmono : (fun z : ℂ => p.leadingCoeff * z ^ p.natDegree) =O[cobounded ℂ]
      (fun z : ℂ => z ^ p.natDegree) := by
    apply IsBigO.of_bound ‖p.leadingCoeff‖
    exact Eventually.of_forall (fun z => by rw [norm_mul])
  have hp : (fun x : ℝ => p.eval (x : ℂ)) =O[atTop]
      (fun x : ℝ => (x : ℂ) ^ p.natDegree) :=
    ((Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).isBigO.trans
      hmono).comp_tendsto real_coe_cobounded
  have hpow : (fun x : ℝ => (x : ℂ) ^ p.natDegree) =o[atTop]
      (fun x : ℝ => Real.exp (4 * x)) := by
    refine IsLittleO.of_bound fun c hc => ?_
    filter_upwards [(isLittleO_pow_exp_pos_mul_atTop p.natDegree
      (by norm_num : (0 : ℝ) < 4)).bound hc] with x hx
    change ‖x ^ p.natDegree‖ ≤ c * ‖Real.exp (4 * x)‖ at hx
    simpa only [norm_pow, Complex.norm_real] using hx
  have hexp : (fun x : ℝ => Real.exp (4 * x)) =O[atTop]
      (fun x : ℝ => counterexample (x : ℂ)) := by
    apply IsBigO.of_bound (Real.exp 6)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (4 * x) = Real.exp 6 * Real.exp (4 * (x - 3 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (real_growth x (by linarith)) (Real.exp_pos _).le
  exact (hp.trans_isLittleO hpow).trans_isBigO hexp

theorem norm_counterexample_real_eventually_ge_one :
    ∀ᶠ x : ℝ in atTop, 1 ≤ ‖counterexample (x : ℂ)‖ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (Real.one_le_exp (by linarith)).trans (real_growth x (by linarith))

/-- No nonzero polynomial with polynomial coefficients can annihilate
the witness: its leading term dominates the sum of all other terms. -/
theorem transcendental_counterexample : Transcendental ℂ[X] counterexample := by
  rw [transcendental_iff]
  intro p hp
  by_contra hne
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hleading := one_bigO_polynomial hlc
  have hrel (x : ℝ) :
      (∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * counterexample (x : ℂ) ^ i) +
      p.leadingCoeff.eval (x : ℂ) * counterexample (x : ℂ) ^ p.natDegree = 0 := by
    have h := congrFun hp (x : ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa only [Finset.sum_range_succ, Finset.sum_apply, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, Polynomial.algebraMap_pi_self_eq_eval,
      Polynomial.coeff_natDegree] using h
  have hlower :
      (fun x : ℝ => ∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * counterexample (x : ℂ) ^ i) =o[atTop]
      (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
        counterexample (x : ℂ) ^ p.natDegree) := by
    apply IsLittleO.fun_sum
    intro i hi
    have hpow : (fun x : ℝ => counterexample (x : ℂ) ^ (i + 1)) =O[atTop]
        (fun x : ℝ => counterexample (x : ℂ) ^ p.natDegree) := by
      apply IsBigO.of_bound'
      filter_upwards [norm_counterexample_real_eventually_ge_one] with x hx
      simp only [norm_pow]
      exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi)
    have h₁ : (fun x : ℝ => (p.coeff i).eval (x : ℂ) *
        counterexample (x : ℂ) ^ i) =o[atTop]
        (fun x : ℝ => counterexample (x : ℂ) ^ (i + 1)) := by
      simpa only [pow_succ'] using (polynomial_littleO (p.coeff i)).mul_isBigO
        (isBigO_refl (fun x : ℝ => counterexample (x : ℂ) ^ i) atTop)
    have h₂ : (fun x : ℝ => counterexample (x : ℂ) ^ p.natDegree) =O[atTop]
        (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
          counterexample (x : ℂ) ^ p.natDegree) := by
      simpa only [one_mul] using hleading.mul
        (isBigO_refl (fun x : ℝ => counterexample (x : ℂ) ^ p.natDegree) atTop)
    exact (h₁.trans_isBigO hpow).trans_isBigO h₂
  obtain ⟨C, hC⟩ := hleading.bound
  have hpos : ∀ᶠ x : ℝ in atTop,
      0 < ‖p.leadingCoeff.eval (x : ℂ) * counterexample (x : ℂ) ^ p.natDegree‖ := by
    filter_upwards [hC, norm_counterexample_real_eventually_ge_one] with x hx hf
    have hpne : p.leadingCoeff.eval (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hx
    have hfne : counterexample (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hf
    exact norm_pos_iff.mpr (mul_ne_zero hpne (pow_ne_zero _ hfne))
  obtain ⟨x, hx⟩ := (hlower.eventuallyLT_norm_of_eventually_pos hpos).exists
  have heq := eq_neg_of_add_eq_zero_left (hrel x)
  rw [heq, norm_neg] at hx
  exact (lt_irrefl _ hx)

/-- The exact witness from the manuscript satisfies the full unconditional goal. -/
theorem isUniversalPowerCounterexample : IsUniversalPowerCounterexample counterexample := by
  exact ⟨differentiable_counterexample, transcendental_counterexample,
    maxModulus_tendsto, fun ε hε γ hγ η hη =>
      counterexample_small_ratio hε hγ hη⟩



/-- Required threshold depends only on the previous coefficient. -/
noncomputable def threshold (n a : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (((n : ℝ) + 1) * Real.exp ((a : ℝ) * radius n) + tailBound) + 1

theorem barrier_comparison_small (Φ : ℝ → ℝ)
    (hthreshold : ∀ (n : ℕ) (u : ℝ),
      Real.exp ((coefficient (n + 1) : ℝ) / 2) ≤ u →
        threshold n (coefficient n) ≤ Φ u)
    {n : ℕ} {z : ℂ} (hz : OnBarrier n z)
    {η : ℝ} (hη : 0 < η) (hh : 3 / η ≤ (n : ℝ)) :
    ‖counterexample z‖ / Φ (maxModulus counterexample ‖z‖) < η := by
  rw [hz.1]
  have hp := hthreshold n _ (peak_lower n)
  change ((n : ℝ) + 1) * (((n : ℝ) + 1) * prefixBound n + tailBound) + 1 ≤
    Φ (maxModulus counterexample (radius n)) at hp
  let B : ℝ := ((n : ℝ) + 1) * prefixBound n + tailBound
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (prefixBound_one n)))
      tailBound_nonneg
  have hp' : ((n : ℝ) + 1) * B + 1 ≤ Φ (maxModulus counterexample (radius n)) := hp
  have hpos : 0 < Φ (maxModulus counterexample (radius n)) := by
    have h := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) hB
    linarith
  have hηn : 1 ≤ η * ((n : ℝ) + 1) := by
    have h := (div_le_iff₀ hη).mp hh
    nlinarith
  apply (div_lt_iff₀ hpos).2
  calc
    ‖counterexample z‖ ≤ B := barrier_upper hz
    _ ≤ (η * ((n : ℝ) + 1)) * B := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hηn hB)
    _ = η * (((n : ℝ) + 1) * B) := by ring
    _ < η * Φ (maxModulus counterexample (radius n)) :=
      mul_lt_mul_of_pos_left (by linarith) hη

theorem comparison_axis_small_eventually (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop)
    {η : ℝ} (hη : 0 < η) {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) :
    ∀ᶠ t in atTop, (γ t).re = 0 →
      ‖counterexample (γ t)‖ / Φ (maxModulus counterexample ‖γ t‖) < η := by
  have hD : Tendsto (fun t => Φ (maxModulus counterexample ‖γ t‖)) atTop atTop :=
    hΦ.comp (maxModulus_tendsto.comp hγ.2)
  filter_upwards [hD.eventually_gt_atTop (max 1 ((axisBound + 1) / η))] with t ht hz
  have hpos : 0 < Φ (maxModulus counterexample ‖γ t‖) :=
    zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
  have h := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt ht)
  apply (div_lt_iff₀ hpos).2
  exact (norm_counterexample_axis hz).trans_lt (by nlinarith)

theorem comparison_small_ratio (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop)
    (hthreshold : ∀ (n : ℕ) (u : ℝ),
      Real.exp ((coefficient (n + 1) : ℝ) / 2) ≤ u →
        threshold n (coefficient n) ≤ Φ u)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) {η : ℝ} (hη : 0 < η) :
    ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
      ‖counterexample (γ t)‖ / Φ (maxModulus counterexample ‖γ t‖) < η := by
  apply arbitrarily_small_on_path (q := fun z =>
    ‖counterexample z‖ / Φ (maxModulus counterexample ‖z‖)) hγ η
  · exact comparison_axis_small_eventually Φ hΦ hη hγ
  · intro R
    obtain ⟨n, hp, hr, _, _, hh⟩ := large_barrier_index R 1 η 0 (by decide)
    refine ⟨radius n, hr, fun z hz hs => ?_⟩
    exact barrier_comparison_small Φ hthreshold ⟨hz, by simpa [hp] using hs⟩ hη hh
  · intro R
    obtain ⟨n, hp, hr, _, _, hh⟩ := large_barrier_index R 1 η 1 (by decide)
    refine ⟨radius n, hr, fun z hz hs => ?_⟩
    exact barrier_comparison_small Φ hthreshold ⟨hz, by simpa [hp] using hs⟩ hη hh

end Schedule

/-- Divergence of Φ suffices; the threshold holds uniformly above a bound. -/
theorem exists_next (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (n a : ℕ) :
    ∃ m : ℕ, 2 * (n + 1) * (n + 2) * (a + (n + 1)) ≤ m ∧
      ∀ u : ℝ, Real.exp ((m : ℝ) / 2) ≤ u → threshold n a ≤ Φ u := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hΦ.eventually_ge_atTop (threshold n a))
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * max 0 K)
  let m := max (2 * (n + 1) * (n + 2) * (a + (n + 1))) N
  refine ⟨m, le_max_left _ _, ?_⟩
  intro u hu
  have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right _ _ : N ≤ m)
  have hKm : K ≤ (m : ℝ) / 2 := by
    linarith [le_max_right (0 : ℝ) K, hN.trans hNm]
  have hKe : K ≤ Real.exp ((m : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((m : ℝ) / 2)]
  exact hK u (hKe.trans hu)

noncomputable def adaptedCoefficients (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Classical.choose (exists_next Φ hΦ n (adaptedCoefficients Φ hΦ n))

@[instance_reducible] noncomputable def adaptedSchedule (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) :
    CoefficientSchedule where
  value := adaptedCoefficients Φ hΦ
  lower n := (Classical.choose_spec (exists_next Φ hΦ n (adaptedCoefficients Φ hΦ n))).1

/-- The witness defeats Φ as well as every positive power simultaneously. -/
theorem prescribedComparison : PrescribedComparisonGoal := by
  intro Φ hΦ
  let : CoefficientSchedule := adaptedSchedule Φ hΦ
  refine ⟨counterexample, isUniversalPowerCounterexample, ?_⟩
  intro γ hγ η hη
  apply comparison_small_ratio Φ hΦ _ hγ hη
  intro n u hu
  exact (Classical.choose_spec (exists_next Φ hΦ n (adaptedCoefficients Φ hΦ n))).2 u hu

end Erdos514.PrescribedComparison
