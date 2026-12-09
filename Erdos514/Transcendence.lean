module

public import Erdos514.SmallRatio

/-!
# Algebraic transcendence and the unconditional negative answer

Use the leading monomial asymptotics for polynomials over ℂ, rather than
merely proving that the witness is not a polynomial function.
-/

@[expose] public section

open Filter Polynomial Bornology Asymptotics
open scoped Topology BigOperators

attribute [local instance] Polynomial.algebraPi

namespace Erdos514.DirectConstruction

theorem real_coe_cobounded :
    Tendsto (fun x : ℝ => (x : ℂ)) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (tendsto_abs_atTop_atTop : Tendsto (fun x : ℝ => |x|) atTop atTop)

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
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (4 * x) = Real.exp 6 * Real.exp (4 * (x - 3 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (real_growth x) (Real.exp_pos _).le
  exact (hp.trans_isLittleO hpow).trans_isBigO hexp

/-- A nonzero complex polynomial has modulus bounded away from zero on
the sufficiently large positive real axis. -/
theorem one_bigO_polynomial {p : ℂ[X]} (hp : p ≠ 0) :
    (fun _ : ℝ => (1 : ℂ)) =O[atTop] (fun x : ℝ => p.eval (x : ℂ)) := by
  have hdeg : (1 : ℂ[X]).degree ≤ p.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hp]
    exact_mod_cast Nat.zero_le p.natDegree
  have h := (Polynomial.isBigO_cobounded_of_degree_le hdeg).comp_tendsto real_coe_cobounded
  simpa only [Function.comp_def, Polynomial.eval_one] using h

theorem norm_counterexample_real_eventually_ge_one :
    ∀ᶠ x : ℝ in atTop, 1 ≤ ‖counterexample (x : ℂ)‖ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (Real.one_le_exp (by linarith)).trans (real_growth x)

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
theorem directConstruction : DirectConstructionGoal := by
  exact ⟨differentiable_counterexample, transcendental_counterexample,
    maxModulus_tendsto, fun ε hε γ hγ η hη =>
      counterexample_small_ratio hε hγ hη⟩

/-- Erdős Problem 514(iii), in the exact original positive-power formulation. -/
theorem not_parts_iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  not_universal_fast_path_of_counterexample directConstruction

end Erdos514.DirectConstruction
