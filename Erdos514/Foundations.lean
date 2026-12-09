module

public import Mathlib
public import Erdos514.DirectConstruction

/-!
# Analytic foundations for the explicit witness

Proofs for coefficient growth, locally uniform convergence,
holomorphicity, and a uniform bound on the imaginary axis. No admissions.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Erdos514.DirectConstruction

theorem coefficient_ge (n : ℕ) : 2 * (n + 1) ≤ coefficient (n + 1) := by
  rw [coefficient]
  have hp : 0 < (n + 2) * (coefficient n + (n + 1)) := by positivity
  have h : 1 ≤ (n + 2) * (coefficient n + (n + 1)) := by omega
  calc
    2 * (n + 1) = (2 * (n + 1)) * 1 := by simp
    _ ≤ (2 * (n + 1)) * ((n + 2) * (coefficient n + (n + 1))) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem coefficient_step (n : ℕ) : coefficient n ≤ coefficient (n + 1) := by
  rw [coefficient]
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

end Erdos514.DirectConstruction
