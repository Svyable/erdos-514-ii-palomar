module

public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.JensenFormula

/-! Hall L2/L4 through Mathlib's existing extended canonical decomposition.
There is no custom multiplicity bookkeeping or removable-singularity
argument. Boundary zeros are explicitly excluded; the logarithmic
identity is asserted only away from zeros. -/

@[expose] public section

open Complex Set Metric Filter MeromorphicOn
open scoped Topology

namespace Erdos514.HallCanonical

/-- Holomorphic nonvanishing at a point implies zero meromorphic order. -/
theorem order_zero_of_analytic_ne_zero {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hz : g z ≠ 0) :
    meromorphicOrderAt g z = 0 :=
  (MeromorphicNFAt.meromorphicOrderAt_eq_zero_iff hg.meromorphicNFAt).2 hz

/-- A holomorphic function nonzero on the boundary has no boundary
divisor. This is the factor that disappears in the extended canonical
decomposition. -/
theorem boundary_divisor_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0) :
    divisor g (sphere (0 : ℂ) 1) = 0 := by
  ext z
  by_cases hz : z ∈ sphere (0 : ℂ) 1
  · have ha := hg z (sphere_subset_closedBall hz)
    have hm : MeromorphicOn g (sphere (0 : ℂ) 1) := fun w hw => hg.meromorphicOn w (sphere_subset_closedBall hw)
    rw [hm.divisor_apply hz,
      order_zero_of_analytic_ne_zero ha (hb z hz)]
    simp
  · exact (divisor g (sphere (0 : ℂ) 1)).apply_eq_zero_of_notMem hz

/-- Existence of the zero-free analytic factor is already in pinned
Mathlib, even without a boundary-zero assumption. -/
theorem exists_disk_canonical_factor {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) (h0 : g 0 ≠ 0) :
    ∃ h : ℂ → ℂ, ECanonicalDecomp g h 1 := by
  have hmer := hg.meromorphicOn
  have hz : (0 : ℂ) ∈ closedBall 0 1 := by simp
  have horder := order_zero_of_analytic_ne_zero (hg 0 hz) h0
  have hconn : IsConnected (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, hz⟩
  have hfinite := (hmer.exists_meromorphicOrderAt_ne_top_iff_forall hconn).1
    ⟨⟨0, hz⟩, by simpa [horder]⟩
  exact hmer.exists_ecanonicalDecomp hfinite

/-- The actual finite logarithmic decomposition used in the Hall
argument, at every nonzero point of the closed disk. The sum is a
finsum against the nonnegative interior divisor. -/
theorem log_norm_canonical_factor {g h : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (D : ECanonicalDecomp g h 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hne : g z ≠ 0) :
    Real.log ‖h z‖ =
      (∑ᶠ a : ℂ, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
        Real.log ‖canonicalFactor 1 a z‖) + Real.log ‖g z‖ := by
  have ho := order_zero_of_analytic_ne_zero (hg z hz) hne
  have ht := (hg z hz).meromorphicTrailingCoeffAt_of_ne_zero hne
  have he := D.log_norm_eq hz ho (by norm_num)
  rw [boundary_divisor_zero hg hb, ht] at he
  simpa using he

/-- Boundary log norms coincide, since every nonzero divisor entry
lies strictly inside and its canonical factor has unit boundary norm. -/
theorem log_norm_boundary_eq {g h : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (D : ECanonicalDecomp g h 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    Real.log ‖h z‖ = Real.log ‖g z‖ := by
  have he := log_norm_canonical_factor hg hb D (sphere_subset_closedBall hz) (hb z hz)
  have hsum : (∑ᶠ a : ℂ, (divisor g (ball (0 : ℂ) 1) a : ℝ) *
        Real.log ‖canonicalFactor 1 a z‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_cases ha : a ∈ ball (0 : ℂ) 1
    · rw [norm_canonicalFactor_eval_circle_eq_one ha hz, Real.log_one, mul_zero]
    · rw [(divisor g (ball (0 : ℂ) 1)).apply_eq_zero_of_notMem ha]
      simp
  rw [hsum, zero_add] at he
  exact he

end Erdos514.HallCanonical
