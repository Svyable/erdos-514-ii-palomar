module

public import Mathlib

/-! The topological anchor for area-only central normalization.
A smaller image circle must meet the unit closed ball about the
normalized center, since that ball contains an omitted point.
No Jordan curve theorem, nearest boundary point, or distortion
estimate is needed. -/

@[expose] public section

open Set Metric

namespace Erdos514.ShortAscent

/-- A connected set that meets the image of the open disk and
contains a point outside the closed disk image must meet the
image of its boundary sphere. -/
theorem image_sphere_anchor {F : ℂ → ℂ} {r : ℝ}
    (ho : IsOpen (F '' ball 0 r))
    (hc : IsClosed (F '' closedBall 0 r))
    {S : Set ℂ} (hS : IsPreconnected S)
    (hin : (S ∩ F '' ball 0 r).Nonempty)
    (hout : (S ∩ (F '' closedBall 0 r)ᶜ).Nonempty) :
    (S ∩ F '' sphere 0 r).Nonempty := by
  by_contra hn
  have hcover : S ⊆ (F '' ball 0 r) ∪ (F '' closedBall 0 r)ᶜ := by
    intro z hz
    by_cases hb : z ∈ F '' closedBall 0 r
    · left
      obtain ⟨v,hv,rfl⟩ := hb
      have hlt : dist v 0 < r := by
        by_contra h
        have he : dist v 0 = r := le_antisymm hv (le_of_not_gt h)
        exact hn ⟨F v,hz,⟨v,he,rfl⟩⟩
      exact ⟨v,hlt,rfl⟩
    · exact Or.inr hb
  obtain ⟨z,_,hz,hzn⟩ := hS _ _ ho hc.isOpen_compl hcover hin hout
  exact hzn (image_mono ball_subset_closedBall hz)

/-- The smaller image circle of a centered disk homeomorphism
contains an anchor of norm at most one when a unit point is omitted. -/
theorem centered_image_sphere_anchor {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e.source = ball 0 1) (h0 : e 0 = 0)
    {w : ℂ} (hw : ‖w‖ = 1) (hwout : w ∉ e.target)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ v ∈ sphere (0:ℂ) r, ‖e v‖ ≤ 1 := by
  have hsub : closedBall (0:ℂ) r ⊆ e.source := by
    rw [he]
    intro v hv
    exact lt_of_le_of_lt hv hr1
  have ho : IsOpen (e '' ball 0 r) :=
    e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsub)
  have hc : IsClosed (e '' closedBall 0 r) :=
    ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn
      (e.continuousOn.mono hsub)).isClosed
  have hin : ((closedBall (0:ℂ) 1) ∩ e '' ball 0 r).Nonempty := by
    refine ⟨0, mem_closedBall_self (by norm_num), ?_⟩
    exact ⟨0, mem_ball_self hr,h0⟩
  have hout : (closedBall (0:ℂ) 1 ∩ (e '' closedBall 0 r)ᶜ).Nonempty := by
    refine ⟨w,?_,?_⟩
    · simp [mem_closedBall,dist_zero_right,hw]
    · rintro ⟨v,hv,rfl⟩
      exact hwout (e.map_source (hsub hv))
  obtain ⟨z,hz,v,hv,rfl⟩ := image_sphere_anchor ho hc
    (convex_closedBall (0:ℂ) 1).isPreconnected hin hout
  exact ⟨v,hv,by simpa [mem_closedBall,dist_zero_right] using hz⟩

end Erdos514.ShortAscent
