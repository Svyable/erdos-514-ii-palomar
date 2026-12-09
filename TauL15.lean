module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import TauCeti.Topology.ConnectedComponents

@[expose] public section

/-!
# Roadmap L15 from Tau Ceti v4.36.0

Isolated experiment; the root package's toolchain is unchanged.

Every component of a strict sublevel set of an entire function has no holes, by the maximum
modulus principle, so it is simply connected by Tau Ceti's
`TauCeti.isSimplyConnected_of_filledHull_subset` (Rudin, *Real and Complex Analysis*,
Theorem 13.11, as formalised there).

`SublevelSimplyConnected` below is a verbatim copy of the root definition in
`Erdos514/ShortAscentAssembly.lean`.
-/

open Set Bornology Metric

namespace Erdos514.TauL15

/-- Verbatim copy of `Erdos514.ShortAscent.SublevelSimplyConnected` (roadmap L15). -/
def SublevelSimplyConnected : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (B : ℝ) (a : ℂ), ‖f a‖ < B →
    IsSimplyConnected (connectedComponentIn {w | ‖f w‖ < B} a)

/-- A point of the closure of a component of an open set that lies in the open set lies in the
component. -/
theorem mem_of_mem_closure_connectedComponentIn {S : Set ℂ} (hS : IsOpen S) {x y : ℂ}
    (hy : y ∈ closure (connectedComponentIn S x)) (hyS : y ∈ S) :
    y ∈ connectedComponentIn S x := by
  have ho : IsOpen (connectedComponentIn S y) := hS.connectedComponentIn
  obtain ⟨z, hzy, hzx⟩ :=
    mem_closure_iff.mp hy _ ho (mem_connectedComponentIn hyS)
  rw [connectedComponentIn_eq hzx]
  rw [← connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn hyS

/-- **Sublevel components have no holes** (maximum modulus principle). -/
theorem filledHull_subset {f : ℂ → ℂ} (hf : Differentiable ℂ f) (B : ℝ) (a : ℂ) :
    TauCeti.filledHull (connectedComponentIn {w | ‖f w‖ < B} a) ⊆
      connectedComponentIn {w | ‖f w‖ < B} a := by
  set S : Set ℂ := {w | ‖f w‖ < B} with hSdef
  set U : Set ℂ := connectedComponentIn S a with hUdef
  have hSo : IsOpen S := isOpen_lt hf.continuous.norm continuous_const
  have hUo : IsOpen U := hSo.connectedComponentIn
  have hUS : U ⊆ S := connectedComponentIn_subset _ _
  intro x hx
  by_contra hxU
  have hCb : IsBounded (connectedComponentIn Uᶜ x) := TauCeti.mem_filledHull_iff.mp hx
  obtain ⟨V, -, hCV, hVc, hVU⟩ :=
    hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn hCb)
  have hxV : x ∈ V := hCV (mem_connectedComponentIn hxU)
  have hFU : frontier V ⊆ U := fun z hz => by
    by_contra hzU
    exact disjoint_left.mp hVU hz hzU
  have hVb : IsBounded V := hVc.isBounded.subset subset_closure
  -- the frontier of `V` is a nonempty compact subset of `U`
  have hVne : V ≠ univ := fun h => by
    rw [h] at hVb
    exact NormedSpace.unbounded_univ ℝ ℂ hVb
  have hFne : (frontier V).Nonempty := nonempty_frontier_iff.mpr ⟨⟨x, hxV⟩, hVne⟩
  have hFc : IsCompact (frontier V) :=
    hVc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z₀, hz₀, hmax⟩ := hFc.exists_isMaxOn hFne hf.continuous.norm.continuousOn
  have hz₀B : ‖f z₀‖ < B := hUS (hFU hz₀)
  -- maximum modulus: `‖f‖ < B` on the closure of `V`
  have hclV : closure V ⊆ S := fun z hz =>
    lt_of_le_of_lt
      (Complex.norm_le_of_forall_mem_frontier_norm_le hVb hf.diffContOnCl
        (fun w hw => hmax hw) hz) hz₀B
  -- the component `T` of `x` in `S` misses `U`, hence lies in the bounded component of `x` in `Uᶜ`
  have hxS : x ∈ S := hclV (subset_closure hxV)
  set T : Set ℂ := connectedComponentIn S x with hTdef
  have hxT : x ∈ T := mem_connectedComponentIn hxS
  have hTU : T ⊆ Uᶜ := fun y hyT hyU => hxU (by
    rw [hUdef, connectedComponentIn_eq hyU, ← connectedComponentIn_eq hyT]
    exact hxT)
  have hTV : T ⊆ V := (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxT
    hTU).trans hCV
  -- so `T` is clopen and bounded, which is impossible in the plane
  have hTc : IsClosed T := closure_subset_iff_isClosed.mp fun y hy =>
    mem_of_mem_closure_connectedComponentIn hSo hy (hclV (closure_mono hTV hy))
  have hTuniv : T = univ := IsClopen.eq_univ ⟨hTc, hSo.connectedComponentIn⟩ ⟨x, hxT⟩
  exact hVne (eq_univ_of_univ_subset (hTuniv ▸ hTV))

/-- **Roadmap L15**, proved from Tau Ceti v4.36.0. -/
theorem sublevelSimplyConnected : SublevelSimplyConnected := fun _ hf B a ha =>
  TauCeti.isSimplyConnected_of_filledHull_subset
    (isOpen_lt hf.continuous.norm continuous_const).connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr ha) (filledHull_subset hf B a)

end Erdos514.TauL15
