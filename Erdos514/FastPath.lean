module

public import Erdos514.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Algebraic.Pi
public import Mathlib.Tactic.Linarith

/-!
# No fast path for Hayman's functions

Proof bodies imported unchanged from the supplied Palomar project, ported
from Svyable/formal-conjectures (erdos-514, commit 4e697de), the source of
google-deepmind/formal-conjectures#8514. Apache-2.0.
The existence of a Hayman function remains a hypothesis.
-/

@[expose] public section

open Filter Polynomial

attribute [local instance] Polynomial.algebraPi

namespace Erdos514.FastPath

theorem not_exists_fast_path {f : ℂ → ℂ} (hM : Tendsto (maxModulus f) atTop atTop)
    (hinf : IsOfInfiniteOrder f) (hfin : HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
      Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  rintro ⟨ε, hε, γ, hγ, hT⟩
  have hMγ : Tendsto (fun t ↦ maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp (hM.comp hγ.2)
  have hfγ : Tendsto (fun t ↦ ‖f (γ t)‖) atTop atTop := by
    refine (hT.atTop_mul_atTop₀ hMγ).congr' ?_
    filter_upwards [hMγ.eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  obtain ⟨C, hC⟩ := hfin γ hγ hfγ
  obtain ⟨T, hTT⟩ := eventually_atTop.1 (hC.and (hT.eventually_ge_atTop 1))
  obtain ⟨r, hMr, hr0, hrε, hrT⟩ := ((hinf (C + 1)).and_eventually
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop (1 / ε)).and
      (eventually_ge_atTop ‖γ T‖)))).exists
  obtain ⟨t, ht, htr⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 hrT
  obtain ⟨hfC, h1⟩ := hTT t ht
  simp only at htr
  rw [htr] at hfC h1
  have hMpos : 0 < maxModulus f r := (Real.exp_pos _).trans hMr
  have hle : maxModulus f r ^ ε ≤ ‖f (γ t)‖ :=
    (one_le_div (Real.rpow_pos_of_pos hMpos ε)).1 h1
  have hεr : 1 ≤ ε * r := by rw [div_le_iff₀ hε] at hrε; linarith
  have hrC := Real.rpow_pos_of_pos hr0 C
  have hlt : Real.exp (r ^ C) < maxModulus f r ^ ε :=
    calc Real.exp (r ^ C) ≤ Real.exp (r ^ (C + 1) * ε) := by
          rw [Real.exp_le_exp, Real.rpow_add_one hr0.ne']
          nlinarith
      _ = Real.exp (r ^ (C + 1)) ^ ε := Real.exp_mul _ _
      _ < maxModulus f r ^ ε := Real.rpow_lt_rpow (Real.exp_pos _).le hMr hε
  linarith

theorem parts_iii_of_hayman
    (hayman : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  intro h
  obtain ⟨f, hf, htrans, hM, hinf, hfin⟩ := hayman
  exact not_exists_fast_path hM hinf hfin (h f hf htrans)

end Erdos514.FastPath
