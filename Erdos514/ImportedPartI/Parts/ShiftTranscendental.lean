/-
Copyright 2026 HongJin HE.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/hongjin-he/erdos-lean/blob/b932841ff3d80f369a5a9308b6b3e88a78dd37ee/ErdosLean/Erdos514/Parts/ShiftTranscendental.lean
Adaptation: module-system headers, imports, namespace, upstream autoImplicit setting.
-/
module

public import Erdos514.ImportedPartI.Defs

@[expose] public section

set_option autoImplicit true


/-! # Erdős #514 — Part: Taylor shifts of transcendental functions are transcendental.
If `shift f n = p` then `f = ∑_{k<n} aₖ zᵏ + zⁿ p`, a polynomial. -/

namespace Erdos514.ImportedPartI

theorem shift_transcendental {f : ℂ → ℂ} (hf : IsTranscendentalEntire f) (n : ℕ) :
    IsTranscendentalEntire (shift f n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [shift_succ, ← differentiableOn_univ,
        Complex.differentiableOn_dslope Filter.univ_mem]
      exact ih.1.differentiableOn
    · rintro ⟨p, hp⟩
      apply ih.2
      refine ⟨Polynomial.C (shift f n 0) + Polynomial.X * p, fun z => ?_⟩
      have h := sub_smul_dslope (shift f n) 0 z
      simp only [sub_zero, smul_eq_mul] at h
      rw [shift_succ] at hp
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, ← hp, h]
      ring

end Erdos514.ImportedPartI
