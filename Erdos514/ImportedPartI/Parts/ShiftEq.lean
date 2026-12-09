/-
Copyright 2026 HongJin HE.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/hongjin-he/erdos-lean/blob/b932841ff3d80f369a5a9308b6b3e88a78dd37ee/ErdosLean/Erdos514/Parts/ShiftEq.lean
Adaptation: module-system headers, imports, namespace, upstream autoImplicit setting.
-/
module

public import Erdos514.ImportedPartI.Defs

@[expose] public section

set_option autoImplicit true


/-! # Erdős #514 — Part: the Taylor-shift identity
`g z = g 0 + z * dslope g 0 z` (Mathlib `sub_smul_dslope`), valid for every function. -/

namespace Erdos514.ImportedPartI

theorem shift_eq_add_mul (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    shift f n z = shift f n 0 + z * shift f (n + 1) z := by
  have h := sub_smul_dslope (shift f n) 0 z
  simp only [sub_zero, smul_eq_mul] at h
  rw [shift_succ, h]; ring

end Erdos514.ImportedPartI
