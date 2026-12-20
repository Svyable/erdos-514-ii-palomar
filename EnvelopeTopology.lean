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

/-- Cutoff certificates compose by maximum, with no accumulated loss. -/
theorem tailDomination_comp {f g h : ℕ → ℕ} {N M : ℕ}
    (hf : (f, g) ∈ TailDomination N)
    (hg : (g, h) ∈ TailDomination M) :
    (f, h) ∈ TailDomination (max N M) := by
  intro n hn
  exact (hf n ((le_max_left N M).trans hn)).trans
    (hg n ((le_max_right N M).trans hn))

/-- Every fixed cutoff is a closed constraint in the product topology. -/
theorem tailDomination_closed (N : ℕ) : IsClosed (TailDomination N) := by
  have heq : TailDomination N =
      ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 n ≤ p.2 n} := by
    ext p
    simp [TailDomination]
  rw [heq]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro hn
  exact isClosed_le ((continuous_apply n).comp continuous_fst)
    ((continuous_apply n).comp continuous_snd)

/-- Uniformly bounded cutoff certificates survive limits. -/
theorem tailDomination_limit {u : ℕ → (ℕ → ℕ) × (ℕ → ℕ)}
    {p : (ℕ → ℕ) × (ℕ → ℕ)} {N : ℕ}
    (hu : Tendsto u atTop (𝓝 p))
    (hb : ∀ᶠ k in atTop, u k ∈ TailDomination N) :
    p ∈ TailDomination N :=
  (tailDomination_closed N).mem_of_tendsto hu hb

/-- The zero-target shadow forgets all distinctions between positive constants. -/
theorem cutoff_shadow_collision :
    (fun _ : ℕ => (1 : ℕ)) ≠ (fun _ : ℕ => 2) ∧
    ∀ N : ℕ,
      (((fun _ : ℕ => 1), (fun _ : ℕ => 0)) ∈ TailDomination N ↔
       ((fun _ : ℕ => 2), (fun _ : ℕ => 0)) ∈ TailDomination N) := by
  constructor
  · intro h
    have hh := congrFun h 0
    omega
  · intro N
    constructor
    · intro h
      have hn : (1 : ℕ) ≤ 0 := h N (Nat.le_refl N)
      omega
    · intro h
      have hn : (2 : ℕ) ≤ 0 := h N (Nat.le_refl N)
      omega

#print axioms tailDomination_comp
#print axioms tailDomination_closed
#print axioms tailDomination_limit
#print axioms cutoff_shadow_collision

/-- Quantitative tail certificates: time and additive slack. -/
def SlackTail (N s : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ n ≥ N, f n ≤ g n + s

theorem slackTail_comp {N M s t : ℕ} {f g h : ℕ → ℕ}
    (hf : SlackTail N s f g) (hg : SlackTail M t g h) :
    SlackTail (max N M) (s + t) f h := by
  intro n hn
  have h1 := hf n ((le_max_left N M).trans hn)
  have h2 := hg n ((le_max_right N M).trans hn)
  omega

/-- Even the full cutoff/slack profile against zero cannot distinguish
a constant sequence from a periodically vanishing sequence. -/
theorem slack_shadow_collision :
    (fun _ : ℕ => 1) ≠ (fun n : ℕ => if n % 2 = 0 then 1 else 0) ∧
    ∀ N s : ℕ,
      SlackTail N s (fun _ => 1) (fun _ => 0) ↔
      SlackTail N s (fun n => if n % 2 = 0 then 1 else 0) (fun _ => 0) := by
  constructor
  · intro h
    have hh := congrFun h 1
    simp at hh
  · intro N s
    constructor
    · intro h n hn
      have hs := h n hn
      change 1 ≤ 0 + s at hs
      change (if n % 2 = 0 then 1 else 0) ≤ 0 + s
      split <;> omega
    · intro h n hn
      have hs := h (2 * N) (by omega)
      change (if (2 * N) % 2 = 0 then 1 else 0) ≤ 0 + s at hs
      have he : (2 * N) % 2 = 0 := by omega
      simp [he] at hs
      change 1 ≤ 0 + s
      omega

#print axioms slackTail_comp
#print axioms slack_shadow_collision

/-- Exact elimination of the intermediate witness. Before the second
cutoff the upper constraint is absent; afterwards the first constraint
is either absent or follows from the combined certificate. -/
theorem slackTail_factorization (N M s t : ℕ) (f h : ℕ → ℕ) :
    SlackTail (max N M) (s + t) f h ↔
      ∃ g : ℕ → ℕ, SlackTail N s f g ∧ SlackTail M t g h := by
  constructor
  · intro hf
    refine ⟨fun n => if N ≤ n then f n - s else 0, ?_, ?_⟩
    · intro n hn
      simp only [ite_eq_left hn]
      omega
    · intro n hn
      by_cases hN : N ≤ n
      · have hb := hf n (max_le hN hn)
        simp only [ite_eq_left hN]
        omega
      · simp [hN]
  · rintro ⟨g, hg, hh⟩
    exact slackTail_comp hg hh

/-- Truncated subtraction is the least pointwise witness satisfying
the first tail constraint. -/
theorem slackTail_least_witness (N s : ℕ) (f g : ℕ → ℕ) :
    SlackTail N s f g ↔
      ∀ n, (if N ≤ n then f n - s else 0) ≤ g n := by
  constructor
  · intro hf n
    by_cases hn : N ≤ n
    · have hb := hf n hn
      simp only [ite_eq_left hn]
      omega
    · simp [hn]
  · intro hg n hn
    have hb := hg n
    simp only [ite_eq_left hn] at hb
    omega

#print axioms slackTail_factorization
#print axioms slackTail_least_witness

end Erdos514.TopologicalShadow
