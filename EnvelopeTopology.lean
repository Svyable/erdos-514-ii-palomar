module

public import Mathlib

@[expose] public section

open Filter Set
open scoped Topology

namespace Erdos514.TopologicalShadow

def TailDomination (N : ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | ∀ n ≥ N, p.1 n ≤ p.2 n}

def Domination : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | ∀ᶠ n in atTop, p.1 n ≤ p.2 n}

theorem domination_eq_iUnion : Domination = ⋃ N, TailDomination N := by
  ext p
  simp only [Domination, TailDomination, mem_setOf_eq, mem_iUnion]
  exact eventually_atTop

/-- A finite-prefix truncation always has a successful tail, even when
the original sequence is not eventually dominated by zero. -/
def truncate (g : ℕ → ℕ) (k : ℕ) (n : ℕ) : ℕ :=
  if n < k then g n else 0

theorem truncate_domination (g : ℕ → ℕ) (k : ℕ) :
    (truncate g k, fun _ => 0) ∈ Domination := by
  change ∀ᶠ n in atTop, truncate g k n ≤ 0
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [truncate, not_lt.mpr hn]

theorem truncate_tendsto (g : ℕ → ℕ) :
    Tendsto (truncate g) atTop (𝓝 g) := by
  apply tendsto_pi_nhds.2
  intro n
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with k hk
  simp [truncate, hk]

theorem constant_one_not_domination :
    ((fun _ : ℕ => 1), (fun _ : ℕ => 0)) ∉ Domination := by
  intro h
  change ∀ᶠ n : ℕ in atTop, (1 : ℕ) ≤ 0 at h
  obtain ⟨n, hn⟩ := h.exists
  omega

theorem domination_not_closed : ¬ IsClosed Domination := by
  intro hc
  apply constant_one_not_domination
  apply hc.mem_of_tendsto
    ((truncate_tendsto (fun _ => 1)).prodMk_nhds tendsto_const_nhds)
  exact Eventually.of_forall (truncate_domination (fun _ => 1))

#print axioms domination_eq_iUnion
#print axioms domination_not_closed

end Erdos514.TopologicalShadow
