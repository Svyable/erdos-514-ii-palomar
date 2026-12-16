module

public import Mathlib

/-!
# Envelope windows (ported)

Ported unchanged in mathematical content from `research/EnvelopeWindows.lean` in
Svyable/erdos-514, draft PR #104 at commit 7dcf7a5 (Lean v4.35.0-rc2, Mathlib only), to this
Lean v4.36.0 package. Only the module header and this note were added. The constructions
follow `research/UniversalLengthEnvelopes.md` in that repository (Lemma 1, Lemma 2 and the
converse direction of Theorem A).
-/

@[expose] public section

/-! Elementary pieces of "Lemma 2" (arbitrarily long polynomial-growth windows) and of the
weak-envelope witness extraction in `research/UniversalLengthEnvelopes.md`, plus the
complex entire function `f(z) = ∑_{k ≥ 1} a_k z^k` built from the same coefficients. -/

open Filter Topology

namespace Erdos514.EnvelopeWindows

/-- The finite minimum `min ({1} ∪ {R_j^(-k) : 1 ≤ j < k})`. -/
noncomputable def minFactor (R : ℕ → ℝ) (k : ℕ) : ℝ :=
  (insert (1 : ℝ) ((Finset.Ico 1 k).image fun j => R j ^ (-(k : ℝ)))).min'
    (Finset.insert_nonempty _ _)

/-- The coefficient `a_k = 2^(-k) exp(-k²) min({1} ∪ {R_j^(-k) : 1 ≤ j < k})`. -/
noncomputable def coef (R : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k

theorem minFactor_le_one (R : ℕ → ℝ) (k : ℕ) : minFactor R k ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem minFactor_le_rpow (R : ℕ → ℝ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    minFactor R k ≤ R j ^ (-(k : ℝ)) :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj, hjk⟩, rfl⟩))

theorem minFactor_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (k : ℕ) : 0 < minFactor R k := by
  unfold minFactor
  rw [Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact one_pos
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact Real.rpow_pos_of_pos (hR j) _

theorem coef_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (k : ℕ) : 0 < coef R k := by
  unfold coef
  have := minFactor_pos hR k
  positivity

/-- Gaussian bound: `a_k r^k ≤ 2^(-k) exp((log r)^2/4)` for every `r ≥ 1`. -/
theorem coef_mul_pow_le_gaussian {R : ℕ → ℝ} (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    coef R k * r ^ k ≤ (1 / 2 : ℝ) ^ k * Real.exp (Real.log r ^ 2 / 4) := by
  have hr0 : 0 < r := by linarith
  have hm : minFactor R k ≤ 1 := minFactor_le_one R k
  have hpow : r ^ k = Real.exp ((k : ℝ) * Real.log r) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]
  have hexp : Real.exp (-((k : ℝ) ^ 2)) * r ^ k ≤ Real.exp (Real.log r ^ 2 / 4) := by
    rw [hpow, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg ((k : ℝ) - Real.log r / 2)]
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hmm : 0 ≤ Real.exp (-((k : ℝ) ^ 2)) * r ^ k := by positivity
  unfold coef
  calc (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k * r ^ k
      = (1 / 2 : ℝ) ^ k * (minFactor R k * (Real.exp (-((k : ℝ) ^ 2)) * r ^ k)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * (1 * Real.exp (Real.log r ^ 2 / 4)) := by
        gcongr
    _ = _ := by ring

/-- Window bound: if `1 ≤ n` and `1 ≤ r ≤ R_n` then `a_k r^k ≤ 2^(-k) r^n` for all `k`. -/
theorem coef_mul_pow_le_window {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R n) (k : ℕ) :
    coef R k * r ^ k ≤ (1 / 2 : ℝ) ^ k * r ^ n := by
  have hr0 : 0 < r := by linarith
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hm0 := minFactor_pos hR k
  have hm1 := minFactor_le_one R k
  have hex : Real.exp (-((k : ℝ) ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (k : ℝ)])
  have hex0 : 0 < Real.exp (-((k : ℝ) ^ 2)) := Real.exp_pos _
  have hcoef : coef R k ≤ (1 / 2 : ℝ) ^ k := by
    unfold coef
    have : Real.exp (-((k : ℝ) ^ 2)) * minFactor R k ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hex hm1 hm0.le zero_le_one
        _ = 1 := one_mul 1
    calc (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k
        = (1 / 2 : ℝ) ^ k * (Real.exp (-((k : ℝ) ^ 2)) * minFactor R k) := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr
      _ = _ := mul_one _
  by_cases hkn : k ≤ n
  · calc coef R k * r ^ k ≤ (1 / 2 : ℝ) ^ k * r ^ k := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ k * r ^ n := by gcongr
  · have hnk : n < k := lt_of_not_ge hkn
    have hle := minFactor_le_rpow R hn hnk
    have hunit : minFactor R k * r ^ k ≤ 1 := by
      calc minFactor R k * r ^ k ≤ R n ^ (-(k : ℝ)) * r ^ k := by
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ R n ^ (-(k : ℝ)) * R n ^ k := by
            have := (hR n).le
            have h0 : 0 ≤ R n ^ (-(k : ℝ)) := Real.rpow_nonneg this _
            gcongr
        _ = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (hR n)]
          simp
    have hrn : 1 ≤ r ^ n := one_le_pow₀ hr1
    have hrk : 0 ≤ r ^ k := by positivity
    unfold coef
    calc (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k * r ^ k
        = (1 / 2 : ℝ) ^ k * (Real.exp (-((k : ℝ) ^ 2)) * (minFactor R k * r ^ k)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * (1 * 1) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) ^ k * r ^ n := by simpa using mul_le_mul_of_nonneg_left hrn hhalf

/-- Weak-envelope witnesses: an envelope that does not eventually dominate any positive
power (with positive constant) has, for every `n ≥ 1`, arbitrarily large points `x` with
`H x < x^(1/(2n))`; in particular one can take `x ≥ exp (2 n²)`. -/
theorem weak_envelope_witness (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : ℝ, Real.exp (2 * (n : ℝ) ^ 2) ≤ x ∧ H x < x ^ (1 / (2 * (n : ℝ))) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hα : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hnot : ¬ ∀ᶠ x : ℝ in atTop, 1 * x ^ (1 / (2 * (n : ℝ))) ≤ H x :=
    fun h => hweak ⟨1, _, one_pos, hα, h⟩
  have hfreq : ∃ᶠ x : ℝ in atTop, ¬ (1 * x ^ (1 / (2 * (n : ℝ))) ≤ H x) := not_eventually.1 hnot
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually (eventually_ge_atTop (Real.exp (2 * (n : ℝ) ^ 2)))).exists
  refine ⟨x, hx2, ?_⟩
  simpa using hx1

/-- The positive-ray series `∑_{k ≥ 1} a_k r^k` (indexed from `0` as `k+1`). -/
noncomputable def series (R : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, coef R (k + 1) * r ^ (k + 1)

private theorem summable_half_succ : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) := by
  simpa [pow_succ] using (summable_geometric_two.mul_right (1 / 2 : ℝ))

private theorem tsum_half_succ : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have h : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k := fun k => by ring
  simp_rw [h]
  rw [tsum_mul_left]
  have : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by simpa using tsum_geometric_two
  rw [this]; norm_num

/-- Summability on the window `1 ≤ r ≤ R_n`. -/
theorem summable_coef_window {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R n) :
    Summable fun k : ℕ => coef R (k + 1) * r ^ (k + 1) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (coef_pos hR _).le (by positivity : (0 : ℝ) ≤ r ^ (k + 1)))
    (fun k => coef_mul_pow_le_window hR hn hr1 hrR (k + 1))
    (summable_half_succ.mul_right _)

/-- `M_f(r) ≤ r^n` on the window `1 ≤ r ≤ R_n` (the summed form of Lemma 2). -/
theorem series_le_window {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R n) : series R r ≤ r ^ n := by
  unfold series
  calc ∑' k : ℕ, coef R (k + 1) * r ^ (k + 1)
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * r ^ n :=
        (summable_coef_window hR hn hr1 hrR).tsum_le_tsum
          (fun k => coef_mul_pow_le_window hR hn hr1 hrR (k + 1))
          (summable_half_succ.mul_right _)
    _ = r ^ n := by rw [tsum_mul_right, tsum_half_succ, one_mul]

/-- Summability for every `r ≥ 1` (Gaussian domination). -/
theorem summable_coef_gaussian {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 1 ≤ r) :
    Summable fun k : ℕ => coef R (k + 1) * r ^ (k + 1) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (coef_pos hR _).le (by positivity : (0 : ℝ) ≤ r ^ (k + 1)))
    (fun k => coef_mul_pow_le_gaussian (R := R) (k + 1) hr)
    (summable_half_succ.mul_right _)

/-- `M_f(r) ≤ exp((log r)^2/4)` for all `r ≥ 1`, i.e. `log M_f(r) ≤ (log r)^2/4`. -/
theorem series_le_gaussian {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 1 ≤ r) :
    series R r ≤ Real.exp (Real.log r ^ 2 / 4) := by
  unfold series
  calc ∑' k : ℕ, coef R (k + 1) * r ^ (k + 1)
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.exp (Real.log r ^ 2 / 4) :=
        (summable_coef_gaussian hR hr).tsum_le_tsum
          (fun k => coef_mul_pow_le_gaussian (R := R) (k + 1) hr)
          (summable_half_succ.mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_half_succ, one_mul]

theorem series_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 1 ≤ r) : 0 < series R r := by
  unfold series
  exact (summable_coef_gaussian hR hr).tsum_pos
    (fun k => mul_nonneg (coef_pos hR _).le (by positivity : (0 : ℝ) ≤ r ^ (k + 1))) 0
    (mul_pos (coef_pos hR _) (by positivity))

/-- The complex power series `f(z) = ∑_{k ≥ 1} a_k z^k` (indexed from `0` as `k+1`). -/
noncomputable def entire (R : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (coef R (k + 1) : ℂ) * z ^ (k + 1)

theorem norm_coef_mul_pow {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (k : ℕ) (z : ℂ) :
    ‖(coef R k : ℂ) * z ^ k‖ = coef R k * ‖z‖ ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coef_pos hR k).le]

/-- (a) The complex series converges absolutely at every `z : ℂ`. -/
theorem summable_norm_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (z : ℂ) :
    Summable fun k : ℕ => ‖(coef R (k + 1) : ℂ) * z ^ (k + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_coef_gaussian hR (le_max_left 1 ‖z‖))
  rw [norm_coef_mul_pow hR]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) _)
    (coef_pos hR _).le

theorem summable_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (z : ℂ) :
    Summable fun k : ℕ => (coef R (k + 1) : ℂ) * z ^ (k + 1) :=
  (summable_norm_entire hR z).of_norm

/-- (b) `|f(z)| ≤ M(|z|)` where `M(r) = ∑ a_k r^k`, valid for every `z` (no `|z| ≥ 1` needed). -/
theorem norm_entire_le {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (z : ℂ) :
    ‖entire R z‖ ≤ series R ‖z‖ := by
  unfold entire series
  refine (norm_tsum_le_tsum_norm (summable_norm_entire hR z)).trans (le_of_eq ?_)
  exact tsum_congr fun k => norm_coef_mul_pow hR (k + 1) z

/-- (b) On the positive real axis `f(r) = M(r)` (for every real `r`). -/
theorem entire_ofReal (R : ℕ → ℝ) (r : ℝ) : entire R (r : ℂ) = (series R r : ℂ) := by
  unfold entire series
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => by push_cast; ring

/-- (b) The maximum modulus of `f` on the circle `|z| = r` (`r ≥ 0`) is attained at `z = r`
and equals `series R r`. -/
theorem norm_entire_ofReal {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 ≤ r) :
    ‖entire R (r : ℂ)‖ = series R r := by
  rw [entire_ofReal, Complex.norm_real, Real.norm_of_nonneg]
  unfold series
  exact tsum_nonneg fun k => mul_nonneg (coef_pos hR _).le (pow_nonneg hr _)

theorem isGreatest_norm_entire_sphere {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r) := by
  refine ⟨⟨(r : ℂ), by simp [abs_of_nonneg hr], norm_entire_ofReal hR hr⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have : ‖z‖ = r := by simpa using hz
  simpa [this] using norm_entire_le hR z

/-- Scalar coefficients `c 0 = 0`, `c k = a_k` for `k ≥ 1`. -/
noncomputable def scalarCoef (R : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (coef R n : ℂ)

/-- The formal power series of `f`. -/
noncomputable def powerSeries (R : ℕ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (scalarCoef R)

theorem powerSeries_radius {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : (powerSeries R).radius = ⊤ := by
  refine (powerSeries R).radius_eq_top_of_summable_norm fun r => ?_
  have hs := summable_norm_entire hR ((r : ℝ) : ℂ)
  rw [← summable_nat_add_iff 1]
  refine hs.congr fun k => ?_
  simp only [powerSeries, FormalMultilinearSeries.ofScalars_norm, scalarCoef,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  rw [norm_coef_mul_pow hR]
  simp only [Complex.norm_real, Real.norm_of_nonneg (coef_pos hR _).le,
    Complex.norm_of_nonneg r.coe_nonneg]

theorem entire_eq_sum {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : entire R = (powerSeries R).sum := by
  funext z
  change _ = FormalMultilinearSeries.ofScalarsSum (scalarCoef R) z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, tsum_eq_zero_add']
  · simp [scalarCoef, entire]
  · simpa [scalarCoef] using summable_entire hR z

/-- (c) `f` has the power series expansion `powerSeries R` on the whole plane. -/
theorem hasFPowerSeriesOnBall_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    HasFPowerSeriesOnBall (entire R) (powerSeries R) 0 ⊤ := by
  have h := (powerSeries R).hasFPowerSeriesOnBall (by rw [powerSeries_radius hR]; exact ENNReal.zero_lt_top)
  rw [powerSeries_radius hR, ← entire_eq_sum hR] at h
  exact h

/-- (c) `f` is entire. -/
theorem analyticOnNhd_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    AnalyticOnNhd ℂ (entire R) Set.univ :=
  fun _ _ => (hasFPowerSeriesOnBall_entire hR).analyticAt_of_mem (by simp)

theorem differentiable_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : Differentiable ℂ (entire R) :=
  fun z => (analyticOnNhd_entire hR z (Set.mem_univ z)).differentiableAt


/-! ### Superpolynomial growth, transcendence, and invertibility of `M_f(r) = series R r` -/

/-- Each term is dominated by `max 1 |r|`-Gaussian terms, so the real series converges at every
real `r`. -/
theorem summable_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (r : ℝ) :
    Summable fun k : ℕ => coef R (k + 1) * r ^ (k + 1) := by
  refine Summable.of_norm_bounded (summable_coef_gaussian hR (le_max_left 1 |r|)) fun _k => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (coef_pos hR _).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) (le_max_right _ _) _)
    (coef_pos hR _).le

/-- Single-term lower bound: `a_{n+1} r^{n+1} ≤ M_f(r)` for `r ≥ 0`. -/
theorem coef_mul_pow_le_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    coef R (n + 1) * r ^ (n + 1) ≤ series R r :=
  (summable_series hR r).le_tsum n fun _ _ => mul_nonneg (coef_pos hR _).le (pow_nonneg hr _)

/-- Superpolynomial growth on the positive ray: `M_f(r) / r^n → ∞` for every `n`. -/
theorem tendsto_series_div_pow_atTop {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (n : ℕ) :
    Tendsto (fun r => series R r / r ^ n) atTop atTop := by
  have hlin : Tendsto (fun r : ℝ => r * coef R (n + 1)) atTop atTop :=
    tendsto_id.atTop_mul_const (coef_pos hR (n + 1))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [le_div_iff₀ (pow_pos hr n)]
  calc r * coef R (n + 1) * r ^ n = coef R (n + 1) * r ^ (n + 1) := by ring
    _ ≤ series R r := coef_mul_pow_le_series hR n hr.le

/-- `M_f(r) → ∞` as `r → ∞`. -/
theorem tendsto_series_atTop {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Tendsto (series R) atTop atTop := by
  simpa using tendsto_series_div_pow_atTop hR 0

/-- `f` is not a polynomial: there is no `p : ℂ[X]` with `f z = p.eval z` for all `z : ℂ`. -/
theorem not_exists_polynomial_eq_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    ¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z := by
  rintro ⟨p, hp⟩
  set d := p.natDegree
  set C := ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖
  have hbound : ∀ r : ℝ, 1 ≤ r → series R r / r ^ d ≤ C := by
    intro r hr
    have hr0 : 0 < r := by linarith
    rw [div_le_iff₀ (pow_pos hr0 d)]
    rw [← norm_entire_ofReal hR hr0.le, hp, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)
  obtain ⟨r, hr, hr1⟩ :=
    (((tendsto_series_div_pow_atTop hR d).eventually_gt_atTop C).and
      (eventually_ge_atTop (1 : ℝ))).exists
  exact absurd (hbound r hr1) (not_le.2 hr)

theorem series_zero (R : ℕ → ℝ) : series R 0 = 0 := by
  simp [series]

/-- `M_f` is continuous on all of `ℝ` (it is the real part of `f` on the real axis). -/
theorem continuous_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : Continuous (series R) := by
  have h : series R = fun r : ℝ => (entire R (r : ℂ)).re := by
    funext r; rw [entire_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp ((differentiable_entire hR).continuous.comp
    Complex.continuous_ofReal)

/-- `M_f` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    StrictMonoOn (series R) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha : (0 : ℝ) ≤ a := ha
  have hb : 0 < b := lt_of_le_of_lt ha hab
  refine Summable.tsum_lt_tsum (i := 0) (fun _ => ?_) ?_ (summable_series hR a)
    (summable_series hR b)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (coef_pos hR _).le
  · simpa using mul_lt_mul_of_pos_left hab (coef_pos hR 1)

theorem series_pos_of_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 < r) :
    0 < series R r := by
  simpa [series_zero] using
    strictMonoOn_series hR (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr.le) hr

/-- `M_f` maps `(0, ∞)` bijectively onto `(0, ∞)`. -/
theorem bijOn_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Set.BijOn (series R) (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun r hr => series_pos_of_pos hR hr,
    (strictMonoOn_series hR).injOn.mono Set.Ioi_subset_Ici_self, fun y hy => ?_⟩
  have hy : (0 : ℝ) < y := hy
  obtain ⟨b, hb⟩ := ((tendsto_series_atTop hR).eventually_ge_atTop y).and
    (eventually_ge_atTop (0 : ℝ)) |>.exists
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hb.2 (continuous_series hR).continuousOn
    ⟨by rw [series_zero]; exact hy.le, hb.1⟩
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxy⟩
  rintro rfl
  rw [series_zero] at hxy
  exact hy.ne hxy

/-- The inverse `s = M_f⁻¹` on positive reals, packaged as an order isomorphism of `(0, ∞)`. -/
noncomputable def seriesOrderIso {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ) :=
  StrictMono.orderIsoOfSurjective ((bijOn_series hR).mapsTo.restrict _ _ _)
    (fun a b hab => (strictMonoOn_series hR) (Set.mem_Ici.2 (le_of_lt a.2))
      (Set.mem_Ici.2 (le_of_lt b.2)) hab)
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := (bijOn_series hR).surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

@[simp] theorem seriesOrderIso_apply {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (r : Set.Ioi (0 : ℝ)) :
    (seriesOrderIso hR r : ℝ) = series R r := rfl

/-- Inverse-function lower bound from an upper bound on `M_f`: if `M_f(r) ≤ x` with `r > 0`,
then `r ≤ s(x)` where `s = M_f⁻¹`. -/
theorem le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (x : Set.Ioi (0 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrx : series R r ≤ x) :
    r ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have h : (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) ≤ (seriesOrderIso hR).symm x :=
    (OrderIso.le_symm_apply _).2 (by
      change (seriesOrderIso hR ⟨r, hr⟩ : ℝ) ≤ x
      simpa using hrx)
  exact h

/-- The window bound for the inverse (`research/UniversalLengthEnvelopes.md`, Lemma 2):
for `1 ≤ n` and `1 ≤ x ≤ R_n^n`, `s(x) ≥ x^(1/n)`. -/
theorem rpow_inv_le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    (x : Set.Ioi (0 : ℝ)) (hx1 : 1 ≤ (x : ℝ)) (hxR : (x : ℝ) ≤ R n ^ n) :
    (x : ℝ) ^ (1 / (n : ℝ)) ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt x.2
  set r : ℝ := (x : ℝ) ^ (1 / (n : ℝ)) with hr_def
  have hr1 : 1 ≤ r := Real.one_le_rpow hx1 (by positivity)
  have hrn : r ^ n = x := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0, one_div_mul_cancel hn0, Real.rpow_one]
  have hrR : r ≤ R n := by
    have : r ^ n ≤ R n ^ n := hrn ▸ hxR
    exact le_of_pow_le_pow_left₀ (by omega) (hR n).le this
  refine le_seriesOrderIso_symm hR x (by linarith) ?_
  calc series R r ≤ r ^ n := series_le_window hR hn hr1 hrR
    _ = x := hrn

/-- The Gaussian bound for the inverse: for every `x ≥ 1`, `s(x) ≥ exp(2 √(log x))`. -/
theorem exp_two_sqrt_log_le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j)
    (x : Set.Ioi (0 : ℝ)) (hx1 : 1 ≤ (x : ℝ)) :
    Real.exp (2 * Real.sqrt (Real.log x)) ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  refine le_seriesOrderIso_symm hR x (Real.exp_pos _) ?_
  calc series R (Real.exp (2 * Real.sqrt (Real.log x)))
      ≤ Real.exp (Real.log (Real.exp (2 * Real.sqrt (Real.log x))) ^ 2 / 4) :=
        series_le_gaussian hR (Real.one_le_exp (by positivity))
    _ = x := by
        rw [Real.log_exp, mul_pow, Real.sq_sqrt hlog]
        rw [show (2 : ℝ) ^ 2 * Real.log x / 4 = Real.log x by ring]
        exact Real.exp_log x.2

/-- The step used in the proof of Theorem A: if additionally `x ≥ exp(2n²)`, then
`s(x) ≥ exp(2n)`. -/
theorem exp_two_mul_le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ}
    (hn : 1 ≤ n) (x : Set.Ioi (0 : ℝ)) (hxR : (x : ℝ) ≤ R n ^ n)
    (hxe : Real.exp (2 * (n : ℝ) ^ 2) ≤ x) :
    Real.exp (2 * (n : ℝ)) ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : 1 ≤ (x : ℝ) := le_trans (Real.one_le_exp (by positivity)) hxe
  refine le_trans ?_ (rpow_inv_le_seriesOrderIso_symm hR hn x hx1 hxR)
  calc Real.exp (2 * (n : ℝ)) = Real.exp (2 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; field_simp
    _ ≤ (x : ℝ) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hxe (by positivity)

/-- Arithmetic core of the converse in Theorem A (`research/UniversalLengthEnvelopes.md`):
if `x ≥ exp(2n²)`, `0 < h < x^(1/(2n))`, `s ≥ x^(1/n)` and `2c ≤ s`, then
`(s - c)/h ≥ exp(n)/2`. Here `s = M_f⁻¹(x)`, `h = H(x)` and `c = |γ(0)|`. -/
theorem half_exp_le_ratio {s c h x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hxe : Real.exp (2 * (n : ℝ) ^ 2) ≤ x) (hh : 0 < h)
    (hhx : h < x ^ (1 / (2 * (n : ℝ)))) (hs : x ^ (1 / (n : ℝ)) ≤ s) (hc : 2 * c ≤ s) :
    Real.exp (n : ℝ) / 2 ≤ (s - c) / h := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  set t : ℝ := x ^ (1 / (2 * (n : ℝ))) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have hsq : x ^ (1 / (n : ℝ)) = t ^ 2 := by
    rw [← Real.rpow_natCast, ht, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    field_simp
  have hte : Real.exp (n : ℝ) ≤ t := by
    calc Real.exp (n : ℝ) = Real.exp (2 * (n : ℝ) ^ 2) ^ (1 / (2 * (n : ℝ))) := by
          rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ t := Real.rpow_le_rpow (Real.exp_pos _).le hxe (by positivity)
  have hts : t ^ 2 ≤ s := hsq ▸ hs
  have hsc : t ^ 2 / 2 ≤ s - c := by linarith
  rw [le_div_iff₀ hh]
  calc Real.exp (n : ℝ) / 2 * h ≤ t / 2 * t :=
        mul_le_mul (by linarith) hhx.le hh.le (by linarith)
    _ = t ^ 2 / 2 := by ring
    _ ≤ s - c := hsc

/-- Witness points `x_n` for a weak envelope (Theorem A); `x_0 = 1` is a dummy value. -/
noncomputable def weakPoint (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) : ℝ :=
  if h : 1 ≤ n then Classical.choose (weak_envelope_witness H hweak n h) else 1

theorem weakPoint_spec (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (2 * (n : ℝ) ^ 2) ≤ weakPoint H hweak n ∧
      H (weakPoint H hweak n) < weakPoint H hweak n ^ (1 / (2 * (n : ℝ))) := by
  unfold weakPoint
  simp only [hn, ↓reduceDIte]
  exact Classical.choose_spec (weak_envelope_witness H hweak n hn)

theorem weakPoint_pos (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) :
    0 < weakPoint H hweak n := by
  by_cases hn : 1 ≤ n
  · exact lt_of_lt_of_le (Real.exp_pos _) (weakPoint_spec H hweak hn).1
  · unfold weakPoint
    simp only [hn, ↓reduceDIte]
    exact one_pos

/-- Window radii `R_n = x_n^(1/n)` used to build `f` in Theorem A. -/
noncomputable def weakRadius (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) : ℝ :=
  weakPoint H hweak n ^ (1 / (n : ℝ))

theorem weakRadius_pos (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) :
    0 < weakRadius H hweak n :=
  Real.rpow_pos_of_pos (weakPoint_pos H hweak n) _

theorem weakRadius_pow (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    {n : ℕ} (hn : 1 ≤ n) :
    weakRadius H hweak n ^ n = weakPoint H hweak n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold weakRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (weakPoint_pos H hweak n).le,
    one_div_mul_cancel hn0, Real.rpow_one]

/-- Radial divergence in the converse of Theorem A. For a weak envelope `H` that is positive
on `(0, ∞)`, build `f` from the window radii `R_n = x_n^(1/n)` and let `s = M_f⁻¹`. Then for
every constant `c` (later `c = |γ(0)|`), `(s(x_n) - c)/H(x_n) → ∞`. Combined with the
radial Lemma 1 (`Lγ(s) ≥ s - |γ(0)|`, `radial_length_lower_bound` below) this gives the
stated failure of any `O(H(M_f))` length bound along `s_n` (`theoremA_not_length_bound`). -/
theorem theoremA_radial_divergence (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) (c : ℝ) :
    Tendsto (fun n : ℕ =>
      ((((seriesOrderIso (weakRadius_pos H hweak)).symm
          ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ) - c)
        / H (weakPoint H hweak n)) atTop atTop := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (n : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num)
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hexp
  have h2 : Tendsto (fun n : ℕ => Real.exp (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, h2.eventually_ge_atTop (2 * c)] with n hn hc
  obtain ⟨hxe, hHx⟩ := weakPoint_spec H hweak hn
  have hxR : ((⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ) ≤
      weakRadius H hweak n ^ n := (weakRadius_pow H hweak hn).ge
  have hx1 : 1 ≤ weakPoint H hweak n := le_trans (Real.one_le_exp (by positivity)) hxe
  have hs := rpow_inv_le_seriesOrderIso_symm (weakRadius_pos H hweak) hn
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ hx1 hxR
  have hs2 := exp_two_mul_le_seriesOrderIso_symm (weakRadius_pos H hweak) hn
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ hxR hxe
  exact half_exp_le_ratio hn hxe (hHpos _ (weakPoint_pos H hweak n)) hHx hs (le_trans hc hs2)

/-- Arc-length parametrization on `[0, ∞)` (the convention of `Erdos514.PathLength`) gives the
endpoint bound `dist (γ a) (γ b) ≤ b - a` for `0 ≤ a ≤ b`. -/
theorem dist_le_of_arcLength {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : dist (γ a) (γ b) ≤ b - a := by
  have hh := eVariationOn.edist_le γ (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [hγ a b ha hab, edist_dist] at hh
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa [ENNReal.toReal_ofReal, dist_nonneg, sub_nonneg.mpr hab] using h

/-- Lemma 1, first-hit form (`research/UniversalLengthEnvelopes.md`): along an arc-length path,
any time `t ≥ 0` with `|γ(t)| ≥ r` satisfies `t ≥ r - |γ(0)|`. -/
theorem sub_norm_le_of_le_norm {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    {r t : ℝ} (ht : 0 ≤ t) (hr : r ≤ ‖γ t‖) : r - ‖γ 0‖ ≤ t := by
  have hd := dist_le_of_arcLength hγ le_rfl ht
  have htri : ‖γ t‖ ≤ ‖γ 0‖ + dist (γ 0) (γ t) := by
    rw [dist_comm, dist_eq_norm]
    calc ‖γ t‖ = ‖γ 0 + (γ t - γ 0)‖ := by congr 1; ring
      _ ≤ ‖γ 0‖ + ‖γ t - γ 0‖ := norm_add_le _ _
  linarith

/-- Lemma 1, full-disc form: the measure of `{t ≥ 0 : |γ(t)| < r}` (returns included) is at
least `r - |γ(0)|` for every arc-length path `γ` and every real `r`. -/
theorem radial_length_lower_bound {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (r : ℝ) :
    ENNReal.ofReal (r - ‖γ 0‖) ≤ MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} := by
  have h0 : ENNReal.ofReal (r - ‖γ 0‖) = MeasureTheory.volume (Set.Ico (0 : ℝ) (r - ‖γ 0‖)) := by
    rw [Real.volume_Ico, sub_zero]
  rw [h0]
  refine MeasureTheory.measure_mono fun t ht => ⟨ht.1, ?_⟩
  by_contra h
  have := sub_norm_le_of_le_norm hγ ht.1 (not_lt.1 h)
  exact absurd ht.2 (not_lt.2 this)

/-- `M_f(s(x)) = x`: the inverse really inverts the positive-ray maximum modulus. -/
theorem series_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (x : Set.Ioi (0 : ℝ)) :
    series R ((seriesOrderIso hR).symm x : ℝ) = x := by
  rw [← seriesOrderIso_apply hR, OrderIso.apply_symm_apply]

/-- Converse of Theorem A, path-length form. For a weak envelope `H` positive on `(0, ∞)`, build
`f` from the window radii `R_n = x_n^(1/n)` and put `s_n = M_f⁻¹(x_n)`. Then for every
arc-length path `γ` on `[0, ∞)` and every real constant `C`, eventually in `n`
`C · H(M_f(s_n)) < |{t ≥ 0 : |γ(t)| < s_n}|`. So no bound `Lγ(r) = O(H(M_f(r)))` holds along
`r = s_n`, for any path. `M_f(s_n)` is written `series R s_n`, the circle maximum by
`isGreatest_norm_entire_sphere`. -/
theorem theoremA_not_length_bound (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (C * H (series (weakRadius H hweak)
          (((seriesOrderIso (weakRadius_pos H hweak)).symm
            ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ))) <
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ <
          (((seriesOrderIso (weakRadius_pos H hweak)).symm
            ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)} := by
  filter_upwards [(theoremA_radial_divergence H hweak hHpos ‖γ 0‖).eventually_gt_atTop
    (max C 0)] with n hn
  set s : ℝ := (((seriesOrderIso (weakRadius_pos H hweak)).symm
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)
  rw [series_seriesOrderIso_symm]
  have hH := hHpos _ (weakPoint_pos H hweak n)
  rw [lt_div_iff₀ hH] at hn
  have hpos : 0 < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hH.le) hn
  have hlt : C * H (weakPoint H hweak n) < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt)
    (radial_length_lower_bound hγ s)

/-- First-hit form of the same failure: eventually in `n`, every time `t ≥ 0` at which `γ`
reaches `|γ(t)| ≥ s_n` satisfies `t > C · H(M_f(s_n))`. -/
theorem theoremA_not_firstHit_bound (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      (((seriesOrderIso (weakRadius_pos H hweak)).symm
          ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ) ≤ ‖γ t‖ →
      C * H (series (weakRadius H hweak)
          (((seriesOrderIso (weakRadius_pos H hweak)).symm
            ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)) < t := by
  filter_upwards [(theoremA_radial_divergence H hweak hHpos ‖γ 0‖).eventually_gt_atTop
    (max C 0)] with n hn t ht hst
  rw [series_seriesOrderIso_symm]
  have hH := hHpos _ (weakPoint_pos H hweak n)
  rw [lt_div_iff₀ hH] at hn
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  exact lt_of_lt_of_le hlt (sub_norm_le_of_le_norm hγ ht hst)

end Erdos514.EnvelopeWindows

#print axioms Erdos514.EnvelopeWindows.coef_pos
#print axioms Erdos514.EnvelopeWindows.coef_mul_pow_le_gaussian
#print axioms Erdos514.EnvelopeWindows.coef_mul_pow_le_window
#print axioms Erdos514.EnvelopeWindows.weak_envelope_witness
#print axioms Erdos514.EnvelopeWindows.summable_coef_window
#print axioms Erdos514.EnvelopeWindows.series_le_window
#print axioms Erdos514.EnvelopeWindows.summable_coef_gaussian
#print axioms Erdos514.EnvelopeWindows.series_le_gaussian
#print axioms Erdos514.EnvelopeWindows.series_pos
#print axioms Erdos514.EnvelopeWindows.norm_coef_mul_pow
#print axioms Erdos514.EnvelopeWindows.summable_norm_entire
#print axioms Erdos514.EnvelopeWindows.summable_entire
#print axioms Erdos514.EnvelopeWindows.norm_entire_le
#print axioms Erdos514.EnvelopeWindows.entire_ofReal
#print axioms Erdos514.EnvelopeWindows.norm_entire_ofReal
#print axioms Erdos514.EnvelopeWindows.isGreatest_norm_entire_sphere
#print axioms Erdos514.EnvelopeWindows.powerSeries_radius
#print axioms Erdos514.EnvelopeWindows.entire_eq_sum
#print axioms Erdos514.EnvelopeWindows.hasFPowerSeriesOnBall_entire
#print axioms Erdos514.EnvelopeWindows.analyticOnNhd_entire
#print axioms Erdos514.EnvelopeWindows.differentiable_entire
#print axioms Erdos514.EnvelopeWindows.summable_series
#print axioms Erdos514.EnvelopeWindows.coef_mul_pow_le_series
#print axioms Erdos514.EnvelopeWindows.tendsto_series_div_pow_atTop
#print axioms Erdos514.EnvelopeWindows.tendsto_series_atTop
#print axioms Erdos514.EnvelopeWindows.not_exists_polynomial_eq_entire
#print axioms Erdos514.EnvelopeWindows.series_zero
#print axioms Erdos514.EnvelopeWindows.continuous_series
#print axioms Erdos514.EnvelopeWindows.strictMonoOn_series
#print axioms Erdos514.EnvelopeWindows.series_pos_of_pos
#print axioms Erdos514.EnvelopeWindows.bijOn_series
#print axioms Erdos514.EnvelopeWindows.seriesOrderIso
#print axioms Erdos514.EnvelopeWindows.seriesOrderIso_apply
#print axioms Erdos514.EnvelopeWindows.le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.rpow_inv_le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.exp_two_sqrt_log_le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.exp_two_mul_le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.half_exp_le_ratio
#print axioms Erdos514.EnvelopeWindows.weakPoint_spec
#print axioms Erdos514.EnvelopeWindows.weakPoint_pos
#print axioms Erdos514.EnvelopeWindows.weakRadius_pos
#print axioms Erdos514.EnvelopeWindows.weakRadius_pow
#print axioms Erdos514.EnvelopeWindows.theoremA_radial_divergence

#print axioms Erdos514.EnvelopeWindows.dist_le_of_arcLength
#print axioms Erdos514.EnvelopeWindows.sub_norm_le_of_le_norm
#print axioms Erdos514.EnvelopeWindows.radial_length_lower_bound
#print axioms Erdos514.EnvelopeWindows.series_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.theoremA_not_length_bound
#print axioms Erdos514.EnvelopeWindows.theoremA_not_firstHit_bound
