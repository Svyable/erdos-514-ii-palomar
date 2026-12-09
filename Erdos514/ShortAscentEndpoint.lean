module

public import Mathlib
public import Erdos514.LocalToGlobalAscent

/-! Close a finite-length conformal ray at its actual finite boundary
endpoint. No Carathéodory extension or boundary local connectivity
hypothesis is required. The variation is preserved by adding the limit. -/

@[expose] public section

open Set Metric Filter
open scoped Topology ENNReal

namespace Erdos514.ShortAscent

/-- A finite-variation half-open arc has a left limit at its right
endpoint, and replacing its endpoint by that limit preserves the
exact extended variation on the closed interval. -/
theorem close_finite_arc {p : ℝ → ℂ}
    (hc : ContinuousOn p (Ico 0 1))
    (hf : BoundedVariationOn p (Ico 0 1)) :
    ∃ q : ℝ → ℂ, EqOn q p (Ico 0 1) ∧
      ContinuousOn q (Icc 0 1) ∧
      eVariationOn q (Icc 0 1) = eVariationOn p (Ico 0 1) ∧
      Tendsto p (𝓝[<] (1:ℝ)) (𝓝 (q 1)) := by
  have hset : Ico (0:ℝ) 1 ∩ Iio 1 = Ico 0 1 := by ext t; simp <;> grind
  have hnh : 𝓝[Ico (0:ℝ) 1] 1 = 𝓝[<] (1:ℝ) := by
    rw [show Ico (0:ℝ) 1 = Iio 1 ∩ Ici 0 by ext t; simp <;> tauto]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (Ici_mem_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨w,hw⟩ := hf.exists_tendsto_left 1
  rw [hset,hnh] at hw
  let q : ℝ → ℂ := fun t => if t < 1 then p t else w
  have hq1 : q 1 = w := by simp [q]
  have heq : EqOn q p (Ico 0 1) := fun t ht => if_pos ht.2
  have hevent : p =ᶠ[𝓝[<] (1:ℝ)] q := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_pos (show t < 1 from ht)).symm
  have hlim : Tendsto q (𝓝[<] (1:ℝ)) (𝓝 (q 1)) := by
    rw [hq1]
    exact hw.congr' hevent
  have hleft : ContinuousWithinAt q (Iic 1) 1 := by
    apply (continuousWithinAt_sdiff_self (s := Iic (1:ℝ)) (x := 1)).1
    rw [show Iic (1:ℝ) \ {1} = Iio 1 by ext t; simp <;> grind]
    exact hlim
  have hcont : ContinuousOn q (Icc 0 1) := by
    intro t ht
    by_cases he : t = 1
    · subst t
      exact hleft.mono (fun x hx => hx.2)
    · have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
      have hct := hc t ht'
      have hloc : Icc (0:ℝ) 1 =ᶠ[𝓝 t] Ico 0 1 := by
        filter_upwards [Iio_mem_nhds ht'.2] with x hx
        simp only [mem_Icc,mem_Ico,mem_Iio] at *
        first
          | exact propext ⟨fun h => ⟨h.1,hx⟩,fun h => ⟨h.1,h.2.le⟩⟩
          | exact ⟨fun h => ⟨h.1,hx⟩,fun h => ⟨h.1,h.2.le⟩⟩
      exact ((hct.congr heq (heq ht')).congr_set hloc.symm)
  refine ⟨q,heq,hcont,?_,by rw [hq1]; exact hw⟩
  rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hleft]
  exact eVariationOn.congr heq

noncomputable def conformalRay (e : OpenPartialHomeomorph ℂ ℂ) (u : ℂ)
    (t : ℝ) : ℂ := e ((t:ℂ)*u)

theorem ray_input_mem {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) : (t:ℂ)*u ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_mul,hu,mul_one,Complex.norm_real,
    Real.norm_of_nonneg ht.1]
  exact ht.2

/-- If the conformal image of a radius has a finite limit, the limit
is in the closure of the image domain but not in the domain itself.
Otherwise continuity of the inverse would force the unit direction
to belong to the open unit disk. -/
theorem conformalRay_limit_boundary {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e.source = ball 0 1) {u w : ℂ} (hu : ‖u‖ = 1)
    (hl : Tendsto (conformalRay e u) (𝓝[<] (1:ℝ)) (𝓝 w)) :
    w ∈ closure e.target ∧ w ∉ e.target := by
  have hinput : Continuous (fun t : ℝ => (t:ℂ)*u) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => (t:ℂ)*u) (𝓝[<] (1:ℝ)) (𝓝 u) := by
    simpa using (hinput.continuousAt (x := (1:ℝ))).continuousWithinAt.tendsto
  have hsrc : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), (t:ℂ)*u ∈ e.source := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ici_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht0
    rw [he]
    exact ray_input_mem hu ⟨ht0,ht⟩
  have htar : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), conformalRay e u t ∈ e.target :=
    hsrc.mono fun t ht => e.map_source ht
  refine ⟨mem_closure_of_tendsto hl htar,?_⟩
  intro hw
  have hback : Tendsto (fun t : ℝ => e.symm (conformalRay e u t))
      (𝓝[<] (1:ℝ)) (𝓝 (e.symm w)) :=
    (e.continuousAt_symm hw).tendsto.comp hl
  have hidentity : (fun t : ℝ => e.symm (conformalRay e u t)) =ᶠ[𝓝[<] (1:ℝ)]
      (fun t : ℝ => (t:ℂ)*u) :=
    hsrc.mono fun t ht => e.left_inv ht
  have heq : e.symm w = u := tendsto_nhds_unique (hback.congr' hidentity) hlim
  have hmem := e.map_target hw
  rw [he,heq,mem_ball,dist_zero_right,hu] at hmem
  exact (lt_irrefl _) hmem

/-- The boundary of a component of a strict continuous sublevel
set is an exact level set. This part of sublevel topology is purely
local and does not require simple connectivity. -/
theorem sublevel_component_boundary {v : ℂ → ℝ} (hv : Continuous v)
    {B : ℝ} {a w : ℂ} (ha : v a < B)
    (hw : w ∈ closure (connectedComponentIn {z | v z < B} a))
    (hn : w ∉ connectedComponentIn {z | v z < B} a) :
    v w = B := by
  let U : Set ℂ := {z | v z < B}
  let D := connectedComponentIn U a
  have hsub : D ⊆ U := connectedComponentIn_subset U a
  have hclosed : IsClosed {z : ℂ | v z ≤ B} := isClosed_le hv continuous_const
  have hDle : D ⊆ {z : ℂ | v z ≤ B} := by
    intro z hz
    have h : v z < B := by simpa only [U, mem_setOf_eq] using hsub hz
    simpa only [mem_setOf_eq] using h.le
  have hle : v w ≤ B := closure_minimal hDle hclosed hw
  refine le_antisymm hle (le_of_not_gt ?_)
  intro hlt
  have ho : IsOpen U := isOpen_lt hv continuous_const
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hlt)
  obtain ⟨x,hx,hxw⟩ := Metric.mem_closure_iff.mp hw r hr
  have hxball : x ∈ ball w r := mem_ball.mpr (by rw [dist_comm]; exact hxw)
  have hconn : IsPreconnected (D ∪ ball w r) :=
    isPreconnected_connectedComponentIn.union x hx hxball (convex_ball w r).isPreconnected
  have hinc : D ∪ ball w r ⊆ U := union_subset hsub hball
  have hmem : a ∈ D ∪ ball w r := Or.inl (mem_connectedComponentIn ha)
  have hh := hconn.subset_connectedComponentIn hmem hinc
  exact hn (hh (Or.inr (mem_ball_self hr)))

/-- Convert the chosen good finite-length ray into the actual
FiniteAscent structure consumed by the verified global theorem.
There is no extra endpoint-value or continuity assumption. -/
theorem finiteAscent_of_good_ray {f : ℂ → ℂ} (hf : Continuous f)
    {a u : ℂ} {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ha : ‖f a‖ = Real.exp s) (hu : ‖u‖ = 1)
    {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e.source = ball 0 1)
    (htarget : e.target = connectedComponentIn {z | ‖f z‖ < Real.exp t} a)
    (hcenter : e 0 = a)
    (hvar : BoundedVariationOn (conformalRay e u) (Ico 0 1))
    (hlower : ∀ r ∈ Ico (0:ℝ) 1, Real.exp (s/2) ≤ ‖f (conformalRay e u r)‖) :
    ∃ p : Erdos514.ArcTime.FiniteAscent f a s t,
      eVariationOn p.path (Icc 0 1) = eVariationOn (conformalRay e u) (Ico 0 1) := by
  have hcont : ContinuousOn (conformalRay e u) (Ico 0 1) := by
    apply e.continuousOn.comp (by fun_prop)
    intro r hr
    rw [he]
    exact ray_input_mem hu hr
  obtain ⟨q,hq,hqc,hqv,hql⟩ := close_finite_arc hcont hvar
  have hb := conformalRay_limit_boundary he hu hql
  rw [htarget] at hb
  have hfinish : ‖f (q 1)‖ = Real.exp t :=
    sublevel_component_boundary hf.norm (by rw [ha]; exact Real.exp_lt_exp.mpr hst)
      hb.1 hb.2
  have hstart : q 0 = a := by
    rw [hq (show (0:ℝ) ∈ Ico 0 1 by norm_num)]
    simp [conformalRay,hcenter]
  have hlow : ∀ r ∈ Icc (0:ℝ) 1, Real.exp (s/2) ≤ ‖f (q r)‖ := by
    intro r hr
    by_cases h : r = 1
    · rw [h,hfinish]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.1,lt_of_le_of_ne hr.2 h⟩
      rw [hq hr']
      exact hlower r hr'
  have hfinite : BoundedVariationOn q (Icc 0 1) := by
    change eVariationOn q (Icc 0 1) ≠ ⊤
    rw [hqv]
    exact hvar
  exact ⟨⟨q,hqc,hfinite,hstart,hfinish,hlow⟩,hqv⟩

end Erdos514.ShortAscent
