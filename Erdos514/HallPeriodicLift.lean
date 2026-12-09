module
public import Erdos514.HallAngularMeasure
public import Erdos514.HallConvolution

@[expose] public section
open Set Metric MeasureTheory
open scoped ENNReal
namespace Erdos514.HallPeriodicLift
open Erdos514.HallGreenGeometry Erdos514.HallAngularMeasure Erdos514.HallConvolution

noncomputable def window (ν : Measure ℝ) : Measure ℝ :=
  ν.restrict (Icc 0 (2*Real.pi))

noncomputable def lift (ν : Measure ℝ) : Measure ℝ :=
  window ν + Measure.map (fun φ : ℝ => φ+2*Real.pi) (window ν) +
    Measure.map (fun φ : ℝ => φ-2*Real.pi) (window ν)

noncomputable def distances (ν : Measure ℝ) (θ : ℝ) : Measure ℝ :=
  Measure.map (fun φ => angularGap φ θ) (window ν)

/-- Three translated copies suffice, including measures with atoms
at the seam. No identification or nonatomic assumption on ν. -/
theorem distances_ball_le_lift (ν : Measure ℝ) {θ s : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi) (hs : 0 < s) :
    distances ν θ (ball (0:ℝ) s) ≤ lift ν (ball θ s) := by
  unfold distances
  rw [Measure.map_apply (continuous_gap θ).measurable measurableSet_ball]
  have hsub := wrapped_arc_subset hθ0 hθ hs
  have hpre : (fun φ : ℝ => angularGap φ θ) ⁻¹' ball (0:ℝ) s ∩
      Icc 0 (2*Real.pi) ⊆
      (ball θ s ∪ ball (θ-2*Real.pi) s ∪ ball (θ+2*Real.pi) s) ∩
        Icc 0 (2*Real.pi) := fun x hx => ⟨hsub hx,hx.2⟩
  have hmass : window ν ((fun φ : ℝ => angularGap φ θ) ⁻¹' ball (0:ℝ) s) ≤
      window ν (ball θ s ∪ ball (θ-2*Real.pi) s ∪ ball (θ+2*Real.pi) s) := by
    unfold window
    rw [Measure.restrict_apply' measurableSet_Icc,
      Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono hpre
  have hplus : (fun φ : ℝ => φ+2*Real.pi) ⁻¹' ball θ s =
      ball (θ-2*Real.pi) s := by
    ext φ
    simp only [mem_preimage,Metric.mem_ball,Real.dist_eq]
    rw [show φ+2*Real.pi-θ=φ-(θ-2*Real.pi) by ring]
  have hminus : (fun φ : ℝ => φ-2*Real.pi) ⁻¹' ball θ s =
      ball (θ+2*Real.pi) s := by
    ext φ
    simp only [mem_preimage,Metric.mem_ball,Real.dist_eq]
    rw [show φ-2*Real.pi-θ=φ-(θ+2*Real.pi) by ring]
  have hp : Measurable (fun φ : ℝ => φ+2*Real.pi) := by fun_prop
  have hm : Measurable (fun φ : ℝ => φ-2*Real.pi) := by fun_prop
  unfold lift
  rw [Measure.add_apply,Measure.add_apply,
    Measure.map_apply hp measurableSet_ball,Measure.map_apply hm measurableSet_ball,
    hplus,hminus]
  calc
    _ ≤ window ν (ball θ s ∪ ball (θ-2*Real.pi) s ∪ ball (θ+2*Real.pi) s) := hmass
    _ ≤ window ν (ball θ s ∪ ball (θ-2*Real.pi) s) +
        window ν (ball (θ+2*Real.pi) s) := measure_union_le _ _
    _ ≤ _ := add_le_add_left (measure_union_le _ _) _

/-- The lift costs at most three times the original mass. -/
theorem lift_mass_le (ν : Measure ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hν : ν Set.univ ≤ ENNReal.ofReal M) :
    lift ν Set.univ ≤ ENNReal.ofReal (3*M) := by
  have hp : Measurable (fun φ : ℝ => φ+2*Real.pi) := by fun_prop
  have hm : Measurable (fun φ : ℝ => φ-2*Real.pi) := by fun_prop
  have hw : window ν Set.univ ≤ ENNReal.ofReal M :=
    (Measure.restrict_apply_le _ _).trans hν
  unfold lift
  rw [Measure.add_apply,Measure.add_apply,Measure.map_apply hp MeasurableSet.univ,
    Measure.map_apply hm MeasurableSet.univ,preimage_univ,preimage_univ]
  calc
    _ ≤ ENNReal.ofReal M+ENNReal.ofReal M+ENNReal.ofReal M := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_add hM hM,← ENNReal.ofReal_add (by positivity) hM]
      exact congrArg ENNReal.ofReal (by ring)

def exceptional (ν : Measure ℝ) (lam : ℝ) : Set ℝ :=
  {θ | ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal (lam*s) ≤ lift ν (ball θ s)}

/-- Connect the real-line weak maximal theorem to the wrapped-angle
exceptional set. The premise is exactly PR #48's real_weak_maximal_bound.
It is exposed explicitly so this file can land independently of #48. -/
theorem exceptional_measure_le (ν : Measure ℝ) {M lam : ℝ}
    (hM : 0 ≤ M) (hν : ν Set.univ ≤ ENNReal.ofReal M) (hlam : 0 < lam)
    (hweak : ∀ (η : Measure ℝ) (R : ℝ),
      volume {θ : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
        ENNReal.ofReal (lam*s) ≤ η (ball θ s)} ≤
        ENNReal.ofReal (10/lam)*η Set.univ) :
    angularVolume (exceptional ν lam) ≤ ENNReal.ofReal (30*M/lam) := by
  have hm := lift_mass_le ν hM hν
  have hsub : exceptional ν lam ⊆
      {θ : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 3*M/lam ∧
        ENNReal.ofReal (lam*s) ≤ lift ν (ball θ s)} := by
    rintro θ ⟨s,hs,hbad⟩
    have hle : ENNReal.ofReal (lam*s) ≤ ENNReal.ofReal (3*M) :=
      hbad.trans ((measure_mono (subset_univ _)).trans hm)
    have hr : lam*s ≤ 3*M :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    exact ⟨s,hs,(le_div_iff₀ hlam).2 (by nlinarith),hbad⟩
  calc
    _ ≤ volume (exceptional ν lam) := Measure.restrict_apply_le _ _
    _ ≤ volume {θ : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 3*M/lam ∧
        ENNReal.ofReal (lam*s) ≤ lift ν (ball θ s)} := measure_mono hsub
    _ ≤ ENNReal.ofReal (10/lam)*lift ν Set.univ := hweak _ _
    _ ≤ ENNReal.ofReal (10/lam)*ENNReal.ofReal (3*M) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)

/-- Outside the same exceptional set, the regular wrapped Poisson
potential is uniformly bounded at every positive radial scale. This
is the exact integration interface required by the finite Hall proof. -/
theorem wrapped_poisson_outside (ν : Measure ℝ) {θ lam x : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2*Real.pi) (hlam : 0 ≤ lam) (hx : 0 < x)
    (hgood : θ ∉ exceptional ν lam) :
    (∫⁻ φ, ENNReal.ofReal (poisson x (dist (angularGap φ θ) (0:ℝ)))
      ∂window ν) ≤ ENNReal.ofReal (8*lam) := by
  have hball (s : ℝ) (hs : 0 < s) :
      distances ν θ (ball (0:ℝ) s) ≤ ENNReal.ofReal (lam*s) := by
    apply (distances_ball_le_lift ν hθ0 hθ hs).trans
    exact (lt_of_not_ge (fun h => hgood ⟨s,hs,h⟩)).le
  have hf : Measurable (fun b : ℝ => ENNReal.ofReal (poisson x (dist b 0))) := by
    unfold poisson
    fun_prop
  rw [← lintegral_map hf (continuous_gap θ).measurable]
  exact poisson_lintegral_le (distances ν θ) (0:ℝ) hx hlam hball

/-- Final wrapped-angle weak-type assembly, adapted from the abstract
HallExceptional argument in merged-to-parent #50. An arbitrary null
set permits zero directions to be discarded before taking real logs.
The result is uniform in every positive radial scale. -/
theorem wrapped_radial_bad_measure_le (ν : Measure ℝ)
    (J : ℝ → ℝ≥0∞) (D : ℝ → ℝ → ℝ≥0∞) (N : Set ℝ)
    {M lam : ℝ} (hM : 0 ≤ M) (hν : ν Set.univ ≤ ENNReal.ofReal M)
    (hlam : 0 < lam)
    (hweak : ∀ (η : Measure ℝ) (R : ℝ),
      volume {θ : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
        ENNReal.ofReal (lam*s) ≤ η (ball θ s)} ≤
        ENNReal.ofReal (10/lam)*η Set.univ)
    {base C j L B : ℝ≥0∞}
    (hj : j ≠ 0) (hjt : j ≠ ⊤)
    (hJ : AEMeasurable J angularVolume)
    (hbudget : (∫⁻ θ, J θ ∂angularVolume) ≤ B)
    (hN : angularVolume N = 0)
    (hmajor : ∀ θ ∈ Icc 0 (2*Real.pi), θ ∉ N → ∀ x : ℝ, 0 < x →
      D x θ ≤ base + J θ + C *
        (∫⁻ φ, ENNReal.ofReal (poisson x (dist (angularGap φ θ) (0:ℝ)))
          ∂window ν))
    (hthreshold : base+j+C*ENNReal.ofReal (8*lam) ≤ L) :
    angularVolume {θ | θ ∈ Icc 0 (2*Real.pi) ∧ ∃ x : ℝ, 0 < x ∧ L < D x θ} ≤
      B/j + ENNReal.ofReal (30*M/lam) := by
  have hsub : {θ | θ ∈ Icc 0 (2*Real.pi) ∧ ∃ x : ℝ, 0 < x ∧ L < D x θ} ⊆
      ({θ | j ≤ J θ} ∪ exceptional ν lam) ∪ N := by
    rintro θ ⟨hθ,x,hx,hbad⟩
    by_contra hout
    have hJgood : J θ ≤ j :=
      le_of_lt (lt_of_not_ge (fun h => hout (Or.inl (Or.inl h))))
    have hgood : θ ∉ exceptional ν lam := fun h => hout (Or.inl (Or.inr h))
    have hNgood : θ ∉ N := fun h => hout (Or.inr h)
    have hP := wrapped_poisson_outside ν hθ.1 hθ.2 hlam.le hx hgood
    have hle : D x θ ≤ L := (hmajor θ hθ hNgood x hx).trans (by
      calc
        _ ≤ base+j+C*ENNReal.ofReal (8*lam) := by gcongr
        _ ≤ L := hthreshold)
    exact (not_lt_of_ge hle) hbad
  have hsing : angularVolume {θ | j ≤ J θ} ≤ B/j :=
    (meas_ge_le_lintegral_div hJ hj hjt).trans (by gcongr)
  calc
    _ ≤ angularVolume (({θ | j ≤ J θ} ∪ exceptional ν lam) ∪ N) :=
      measure_mono hsub
    _ ≤ angularVolume ({θ | j ≤ J θ} ∪ exceptional ν lam) + angularVolume N :=
      measure_union_le _ _
    _ ≤ (angularVolume {θ | j ≤ J θ} + angularVolume (exceptional ν lam)) +
        angularVolume N := add_le_add_left (measure_union_le _ _) _
    _ ≤ _ := by
      rw [hN,add_zero]
      exact add_le_add hsing (exceptional_measure_le ν hM hν hlam hweak)

end Erdos514.HallPeriodicLift

#print axioms Erdos514.HallPeriodicLift.distances_ball_le_lift
#print axioms Erdos514.HallPeriodicLift.lift_mass_le
#print axioms Erdos514.HallPeriodicLift.exceptional_measure_le
#print axioms Erdos514.HallPeriodicLift.wrapped_poisson_outside

#print axioms Erdos514.HallPeriodicLift.wrapped_radial_bad_measure_le
