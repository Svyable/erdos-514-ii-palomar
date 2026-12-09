module

public import Erdos514.Bounds

/-! Assembly of the analytic and topological estimates. -/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos514.DirectConstruction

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

/-- There are barriers of either parity beyond every specified radius. -/
theorem large_barrier_index (R ε η : ℝ) (p : ℕ) (hp : p < 2) :
    ∃ n : ℕ, n % 2 = p ∧ R ≤ radius n ∧
      1 / ε ≤ (n : ℝ) ∧ tailBound ≤ (n : ℝ) ∧ 3 / η ≤ (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max R (max (1 / ε) (max tailBound (3 / η))))
  let n := 2 * N + p
  have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N ≤ n by dsimp [n]; omega)
  have h := hN.trans hle
  simp only [max_le_iff] at h
  refine ⟨n, ?_, ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  · dsimp [n]
    omega
  · unfold radius
    linarith [h.1]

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

end Erdos514.DirectConstruction
