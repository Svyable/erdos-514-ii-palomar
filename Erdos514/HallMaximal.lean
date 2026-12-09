module

public import Mathlib
public import Mathlib.MeasureTheory.Covering.Vitali

/-! Weak maximal bounds with arbitrary positive measures. Use the
existing Mathlib five-ball covering theorem instead of implementing
shifted dyadic grids. Atoms in the input measure are allowed. -/

@[expose] public section

open Set Metric MeasureTheory Function
open scoped ENNReal

namespace Erdos514.HallMaximal

/-- Abstract weak covering estimate. The exceptional set need not be
measurable; its outer measure is bounded by the total input mass.
The input is a bounded-radius family of witness balls with an
enlarged-ball measure budget. -/
theorem weak_covering_bound {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) (A : Set X) (R : ℝ) (C : ℝ≥0∞)
    (hw : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      μ (ball x (5*r)) ≤ C * ν (ball x r)) :
    μ A ≤ C * ν univ := by
  classical
  let t : Set (X × ℝ) := {p | p.1 ∈ A ∧ 0 < p.2 ∧ p.2 ≤ R ∧
    μ (ball p.1 (5*p.2)) ≤ C * ν (ball p.1 p.2)}
  obtain ⟨u, hut, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      t Prod.fst Prod.snd R (fun a ha => ha.2.2.1) 5 (by norm_num)
  have hcount : u.Countable := hdisj.countable_of_nonempty_interior (fun a ha => by
    rw [isOpen_ball.interior_eq]
    exact ⟨a.1, mem_ball_self (hut ha).2.1⟩)
  have : Countable u := hcount.to_subtype
  have hA : A ⊆ ⋃ a : u, ball a.val.1 (5*a.val.2) := by
    intro x hx
    obtain ⟨r, hr, hrR, hbudget⟩ := hw x hx
    have ht : (x,r) ∈ t := ⟨hx,hr,hrR,hbudget⟩
    obtain ⟨a, ha, hsub⟩ := hcover (x,r) ht
    exact mem_iUnion.mpr ⟨⟨a,ha⟩, hsub (mem_ball_self hr)⟩
  have hpair : Pairwise (Disjoint on fun a : u => ball a.val.1 a.val.2) := by
    intro a b hab
    exact hdisj a.property b.property (Subtype.val_injective.ne hab)
  calc
    μ A ≤ μ (⋃ a : u, ball a.val.1 (5*a.val.2)) := measure_mono hA
    _ ≤ ∑' a : u, μ (ball a.val.1 (5*a.val.2)) := measure_iUnion_le _
    _ ≤ ∑' a : u, C * ν (ball a.val.1 a.val.2) :=
      ENNReal.tsum_le_tsum (fun a => (hut a.property).2.2.2)
    _ = C * ∑' a : u, ν (ball a.val.1 a.val.2) := ENNReal.tsum_mul_left
    _ = C * ν (⋃ a : u, ball a.val.1 a.val.2) := by
      rw [measure_iUnion (μ := ν) hpair (fun _ => measurableSet_ball)]
    _ ≤ C * ν univ := by
      gcongr
      exact subset_univ _

/-- The one-dimensional centered maximal estimate, for any positive
measure (not necessarily absolutely continuous). This gives the
circle estimate after restricting a periodic lift to three periods. -/
theorem real_weak_maximal_bound (ν : Measure ℝ) (R lam : ℝ) (hlam : 0 < lam) :
    volume {x : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ENNReal.ofReal (lam*r) ≤ ν (ball x r)} ≤
      ENNReal.ofReal (10/lam) * ν univ := by
  apply weak_covering_bound volume ν _ R (ENNReal.ofReal (10/lam))
  intro x hx
  obtain ⟨r, hr, hrR, h⟩ := hx
  refine ⟨r, hr, hrR, ?_⟩
  rw [Real.volume_ball]
  calc
    ENNReal.ofReal (2*(5*r)) =
        ENNReal.ofReal (10/lam) * ENNReal.ofReal (lam*r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    _ ≤ ENNReal.ofReal (10/lam) * ν (ball x r) := by gcongr

/-- The centered maximal estimate directly on the additive metric
circle, with its Haar measure of total mass T. No periodic lift,
boundary conventions for dyadic grids, or nonatomic input assumption
is required. The antipodal/full-circle case can be included separately
using the total mass. -/
theorem circle_weak_maximal_bound {T : ℝ} [Fact (0 < T)]
    (ν : Measure (AddCircle T)) (R lam : ℝ) (hlam : 0 < lam) :
    volume {x : AddCircle T | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ENNReal.ofReal (lam*r) ≤ ν (ball x r)} ≤
      ENNReal.ofReal (10/lam) * ν univ := by
  apply weak_covering_bound volume ν _ R (ENNReal.ofReal (10/lam))
  intro x hx
  obtain ⟨r, hr, hrR, h⟩ := hx
  refine ⟨r, hr, hrR, ?_⟩
  calc
    volume (ball x (5*r)) ≤ volume (closedBall x (5*r)) :=
      measure_mono ball_subset_closedBall
    _ = ENNReal.ofReal (min T (2*(5*r))) := AddCircle.volume_closedBall T (5*r)
    _ ≤ ENNReal.ofReal (2*(5*r)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal (10/lam) * ENNReal.ofReal (lam*r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    _ ≤ ENNReal.ofReal (10/lam) * ν (ball x r) := by gcongr

end Erdos514.HallMaximal
