/-
Copyright 2026 HongJin HE.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/hongjin-he/erdos-lean/blob/b932841ff3d80f369a5a9308b6b3e88a78dd37ee/ErdosLean/Erdos514/Parts/ShiftDifferentiable.lean
Adaptation: module-system headers, imports, namespace, upstream autoImplicit setting.
-/
module

public import Erdos514.ImportedPartI.Defs

@[expose] public section

set_option autoImplicit true


/-! # Erdős #514 — Part: Taylor shifts of entire functions are entire
Induction on `n` with `Complex.differentiableOn_dslope` (removable singularity). -/

namespace Erdos514.ImportedPartI

theorem shift_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    Differentiable ℂ (shift f n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [shift_succ, ← differentiableOn_univ,
      Complex.differentiableOn_dslope Filter.univ_mem]
    exact ih.differentiableOn

end Erdos514.ImportedPartI
