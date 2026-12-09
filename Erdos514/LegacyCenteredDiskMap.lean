module

public import Erdos514.ImportedRiemannMapping
public import Erdos514.ShortAscentEndpoint

@[expose] public section

/-! Adapter to the legacy Riemann-map port, module-ported for the Palomar submission.
The endpoint and variation lemmas do not depend on any Riemann-map implementation. -/

open Set Metric

namespace Erdos514.ShortAscent

/-- A Riemann map centered at the prescribed starting point. -/
theorem exists_centered_disk_map {D : Set ℂ} (ho : IsOpen D)
    (hs : IsSimplyConnected D) (hp : D ≠ univ) {a : ℂ} (ha : a ∈ D) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = ball 0 1 ∧ e.target = D ∧ e 0 = a ∧
      DifferentiableOn ℂ e (ball 0 1) := by
  obtain ⟨f,hfa,hfb,hfd,hda⟩ :=
    OAI.StrictHotSpots.Riemann.exists_normalized_bijective ho hs hp ⟨a,ha⟩
  obtain ⟨e,he,hes,het,hdi,_⟩ :=
    OAI.StrictHotSpots.Riemann.exists_biholomorphic_inverse ho
      hs.isPathConnected.isConnected.isPreconnected hfd hfb ha (norm_pos_iff.mp hda)
  refine ⟨e.symm,het,hes,?_,hdi⟩
  have hmem : a ∈ e.source := hes.symm ▸ ha
  have hval : e a = 0 := by rw [he]; exact hfa
  simpa only [hval] using e.left_inv hmem

end Erdos514.ShortAscent
