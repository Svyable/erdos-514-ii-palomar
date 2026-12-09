module

public import Erdos514.DominatingThreshold

/-!
# Reduce the radial-envelope theorem to local sector spikes

The global construction is a locally uniformly convergent sum of entire
spikes supported approximately in pairwise disjoint open regions.
The only remaining analytic input is the single-spike existence statement.
It is explicitly assumed, not asserted as an axiom or admitted theorem.
The companion classical proof uses bounded-annular-sector Cauchy integrals.
-/

@[expose] public section

open Filter Set Polynomial Bornology Asymptotics
open scoped Topology BigOperators

attribute [local instance] Polynomial.algebraPi

namespace Erdos514.LocalizedEnvelope

noncomputable def weight (n : ℕ) : ℝ := Real.exp (-(n : ℝ))

noncomputable def error : ℝ := ∑' n : ℕ, weight n

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

theorem summable_weight : Summable weight := Real.summable_exp_neg_nat

/-- The entire spike is allowed to depend on the desired peak height.
Its exterior bound and compact-disk bound are independent of that height. -/
structure LocalSpike (U : Set ℂ) (n : ℕ) (A : ℝ) where
  term : ℂ → ℂ
  point : ℂ
  entire : Differentiable ℂ term
  small_disk : ∀ z, ‖z‖ ≤ (n : ℝ) + 1 → ‖term z‖ ≤ weight n
  small_off : ∀ z, z ∉ U → ‖term z‖ ≤ weight n
  point_mem : point ∈ U
  point_norm : ‖point‖ = (n : ℝ) + 2
  point_large : A ≤ ‖term point‖
  finite_order : ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
    ∀ z : ℂ, ‖z‖ = r → ‖term z‖ + error ≤ Real.exp (r ^ C)

/-- Only this local existence lemma remains to be supplied by the
classical Cauchy-integral construction. The regions are fixed once and
for all, independently of the height or any comparison family. -/
def LocalizedSpikeExistence : Prop :=
  ∃ U : ℕ → Set ℂ, (∀ n, IsOpen (U n)) ∧
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    ∀ (n : ℕ) (A : ℝ), Nonempty (LocalSpike (U n) n A)

structure SpikeFamily (g : ℕ → ℕ) where
  U : ℕ → Set ℂ
  open_U : ∀ n, IsOpen (U n)
  disjoint_U : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  spike : ∀ n : ℕ, LocalSpike (U n) n
    ((g (n + 2) : ℝ) + Real.exp ((n : ℝ) + 2) + error)

namespace SpikeFamily

variable {g : ℕ → ℕ} (S : SpikeFamily g)

def term (n : ℕ) : ℂ → ℂ := (S.spike n).term

def point (n : ℕ) : ℂ := (S.spike n).point

theorem point_norm (n : ℕ) : ‖S.point n‖ = (n : ℝ) + 2 :=
  (S.spike n).point_norm

noncomputable def sum (z : ℂ) : ℂ := ∑' n : ℕ, S.term n z

noncomputable def majorant (R : ℝ) (n : ℕ) : ℝ :=
  if R ≤ (n : ℝ) + 1 then weight n
  else max 0 (sSup ((fun z : ℂ => ‖S.term n z‖) '' Metric.closedBall 0 R))

theorem majorant_nonneg (R : ℝ) (n : ℕ) : 0 ≤ S.majorant R n := by
  unfold majorant
  split
  · exact weight_nonneg n
  · exact le_max_left _ _

theorem norm_term_le_majorant {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖S.term n z‖ ≤ S.majorant R n := by
  unfold majorant
  split
  next h => exact (S.spike n).small_disk z (hz.trans h)
  next h =>
    have hc : Continuous (fun w : ℂ => ‖S.term n w‖) :=
      (S.spike n).entire.continuous.norm
    have hb := ((isCompact_closedBall (0 : ℂ) R).image hc).bddAbove
    apply le_trans (le_csSup hb _) (le_max_right _ _)
    exact ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩

theorem summable_majorant (R : ℝ) : Summable (S.majorant R) := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  apply (summable_nat_add_iff N).mp
  refine summable_weight.of_nonneg_of_le (fun i => S.majorant_nonneg _ _) ?_
  intro i
  have hc : (N : ℝ) ≤ ((i + N : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ i + N by omega)
  rw [majorant, if_pos (show R ≤ ((i + N : ℕ) : ℝ) + 1 by linarith [hN.trans hc])]
  unfold weight
  apply Real.exp_le_exp.mpr
  push_cast
  linarith [show (0 : ℝ) ≤ N by positivity]

theorem summable_terms (z : ℂ) : Summable (fun n => S.term n z) :=
  (S.summable_majorant ‖z‖).of_norm_bounded (S.norm_term_le_majorant le_rfl)

theorem differentiable_sum : Differentiable ℂ S.sum := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_right, R]
  have hd : DifferentiableOn ℂ S.sum (Metric.ball (0 : ℂ) R) := by
    unfold sum
    apply Complex.differentiableOn_tsum_of_summable_norm (S.summable_majorant R)
      (fun i => (S.spike i).entire.differentiableOn) Metric.isOpen_ball
    intro i w hw
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact S.norm_term_le_majorant hw'.le i
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

theorem norm_sum_outside {z : ℂ} (hz : ∀ n, z ∉ S.U n) :
    ‖S.sum z‖ ≤ error := by
  unfold sum error
  exact tsum_of_norm_bounded summable_weight.hasSum
    (fun i => (S.spike i).small_off z (hz i))

/-- In one region, every other term is summably small. -/
theorem norm_remainder_le {z : ℂ} {j : ℕ} (hz : z ∈ S.U j) :
    ‖S.sum z - S.term j z‖ ≤ error := by
  unfold sum error
  rw [(S.summable_terms z).tsum_eq_add_tsum_ite j, add_sub_cancel_left]
  apply tsum_of_norm_bounded summable_weight.hasSum
  intro i
  by_cases hi : i = j
  · simp [hi, weight_nonneg]
  · rw [if_neg hi]
    exact (S.spike i).small_off z
      (fun h => (Set.disjoint_left.1 (S.disjoint_U i j hi)) h hz)

theorem norm_sum_le_of_mem {z : ℂ} {j : ℕ} (hz : z ∈ S.U j) :
    ‖S.sum z‖ ≤ ‖S.term j z‖ + error := by
  have h := norm_add_le (S.term j z) (S.sum z - S.term j z)
  rw [show S.term j z + (S.sum z - S.term j z) = S.sum z by abel] at h
  exact h.trans (add_le_add_right (S.norm_remainder_le hz) _)

theorem peak_lower (n : ℕ) :
    (g (n + 2) : ℝ) + Real.exp ((n : ℝ) + 2) ≤ ‖S.sum (S.point n)‖ := by
  have hrem : ‖S.sum (S.point n) - S.term n (S.point n)‖ ≤ error :=
    S.norm_remainder_le (S.spike n).point_mem
  have h := norm_sub_le (S.sum (S.point n)) (S.sum (S.point n) - S.term n (S.point n))
  rw [show S.sum (S.point n) - (S.sum (S.point n) - S.term n (S.point n)) = S.term n (S.point n) by abel] at h
  have hbig := (S.spike n).point_large
  change _ ≤ ‖S.term n (S.point n)‖ at hbig
  linarith

/-- The circle maximum dominates every point in its disk by the maximum
modulus principle. The compactness argument also handles boundedness of
the real-valued conditional supremum. -/
theorem le_maxModulus_of_norm_le {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z‖ ≤ r) : ‖S.sum z‖ ≤ maxModulus S.sum r := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  have hne : U.Nonempty := Metric.nonempty_ball.mpr hr
  have hd : DiffContOnCl ℂ S.sum U := S.differentiable_sum.diffContOnCl
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
  have hwr : ‖w‖ = r := by
    simpa [U, frontier_ball (0 : ℂ) hr.ne', Metric.mem_sphere, dist_zero_right] using hw
  have hzcl : z ∈ closure U := by
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hbound : BddAbove (Set.range (fun v : {v : ℂ // ‖v‖ = r} => ‖S.sum v‖)) := by
    refine ⟨‖S.sum w‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    apply hmax
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simp [Metric.mem_closedBall, dist_zero_right, v.property]
  exact (hmax hzcl).trans (le_ciSup hbound ⟨w, hwr⟩)

theorem maxModulus_tendsto : Tendsto (maxModulus S.sum) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine eventually_atTop.2 ⟨(n : ℝ) + 2, fun r hr => ?_⟩
  have hpos : 0 < r := by linarith [show (0 : ℝ) ≤ n by positivity]
  calc
    b ≤ (n : ℝ) + 2 + 1 := by linarith
    _ ≤ Real.exp ((n : ℝ) + 2) := Real.add_one_le_exp _
    _ ≤ ‖S.sum (S.point n)‖ := by
      linarith [S.peak_lower n, show (0 : ℝ) ≤ g (n + 2) by positivity]
    _ ≤ maxModulus S.sum r := S.le_maxModulus_of_norm_le hpos (by rw [S.point_norm]; exact hr)

theorem discrete_envelope : ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ maxModulus S.sum (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hr : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
  have hp : ‖S.point k‖ ≤ ((k + 2 : ℕ) : ℝ) := by rw [S.point_norm]; push_cast; rfl
  exact (show (g (k + 2) : ℝ) ≤ ‖S.sum (S.point k)‖ by
    linarith [S.peak_lower k, Real.exp_pos ((k : ℝ) + 2)]).trans
    (S.le_maxModulus_of_norm_le hr hp)

/-- An escaping path on which the sum diverges eventually stays in one
open region. The connected tail cannot move between disjoint regions. -/
theorem eventually_in_one_region {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hescape : Tendsto (fun t => ‖S.sum (γ t)‖) atTop atTop) :
    ∃ j : ℕ, ∀ᶠ t in atTop, γ t ∈ S.U j := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hescape.eventually_gt_atTop error)
  have hU : ∀ t ≥ T, γ t ∈ ⋃ j, S.U j := by
    intro t ht
    by_contra hn
    have ho : ∀ j, γ t ∉ S.U j := fun j hj => hn (mem_iUnion.mpr ⟨j, hj⟩)
    exact (not_lt_of_ge (S.norm_sum_outside ho)) (hT t ht)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hU T le_rfl)
  let V : Set ℂ := ⋃ k : {k : ℕ // k ≠ j}, S.U k.1
  have hV : IsOpen V := isOpen_iUnion (fun k => S.open_U k.1)
  have hdis : Disjoint (S.U j) V := by
    apply Set.disjoint_left.2
    intro z hz hV'
    obtain ⟨k, hk⟩ := mem_iUnion.mp hV'
    exact (Set.disjoint_left.1 (S.disjoint_U k.1 j k.property)) hk hz
  have hcover : γ '' Ici T ⊆ S.U j ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hU t ht)
    by_cases he : k = j
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, he⟩, hk⟩)
  have hpre : IsPreconnected (γ '' Ici T) :=
    isPreconnected_Ici.image γ hγ.continuousOn
  have hmeet : (γ '' Ici T ∩ S.U j).Nonempty :=
    ⟨γ T, ⟨⟨T, le_rfl, rfl⟩, hj⟩⟩
  have hsub := hpre.subset_left_of_subset_union (S.open_U j) hV hdis hcover hmeet
  exact ⟨j, eventually_atTop.2 ⟨T, fun t ht => hsub ⟨t, ht, rfl⟩⟩⟩

theorem finite_order_on_paths : HasFiniteOrderOnAsymptoticPaths S.sum := by
  intro γ hγ hescape
  obtain ⟨j, hj⟩ := S.eventually_in_one_region hγ.1 hescape
  obtain ⟨C, hC⟩ := (S.spike j).finite_order
  refine ⟨C, ?_⟩
  filter_upwards [hj, hγ.2.eventually hC] with t ht hc
  exact (S.norm_sum_le_of_mem ht).trans (hc (γ t) rfl)

theorem point_radius_tendsto : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop

theorem point_cobounded : Tendsto S.point atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  simpa only [S.point_norm] using point_radius_tendsto

/-- Polynomial values are negligible compared with the exponential
lower bound at the peak sequence. -/
theorem polynomial_littleO (p : ℂ[X]) :
    (fun n : ℕ => p.eval (S.point n)) =o[atTop] (fun n : ℕ => S.sum (S.point n)) := by
  have hmono : (fun z : ℂ => p.leadingCoeff * z ^ p.natDegree) =O[cobounded ℂ]
      (fun z : ℂ => z ^ p.natDegree) := by
    apply IsBigO.of_bound ‖p.leadingCoeff‖
    exact Eventually.of_forall (fun z => by rw [norm_mul])
  have hp : (fun n : ℕ => p.eval (S.point n)) =O[atTop]
      (fun n : ℕ => S.point n ^ p.natDegree) :=
    ((Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).isBigO.trans
      hmono).comp_tendsto S.point_cobounded
  have hpow : (fun n : ℕ => S.point n ^ p.natDegree) =o[atTop]
      (fun n : ℕ => Real.exp ((n : ℝ) + 2)) := by
    refine IsLittleO.of_bound fun c hc => ?_
    have h := ((isLittleO_pow_exp_pos_mul_atTop p.natDegree
      (by norm_num : (0 : ℝ) < 1)).comp_tendsto point_radius_tendsto).bound hc
    filter_upwards [h] with n hn
    change ‖((n : ℝ) + 2) ^ p.natDegree‖ ≤ c * ‖Real.exp (1 * ((n : ℝ) + 2))‖ at hn
    simp only [one_mul, norm_pow] at hn ⊢
    simpa [S.point_norm, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2)] using hn
  have hexp : (fun n : ℕ => Real.exp ((n : ℝ) + 2)) =O[atTop]
      (fun n : ℕ => S.sum (S.point n)) := by
    apply IsBigO.of_bound'
    refine Eventually.of_forall fun n => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [S.peak_lower n, show (0 : ℝ) ≤ g (n + 2) by positivity]
  exact (hp.trans_isLittleO hpow).trans_isBigO hexp

theorem one_bigO_polynomial {p : ℂ[X]} (hp : p ≠ 0) :
    (fun _ : ℕ => (1 : ℂ)) =O[atTop] (fun n : ℕ => p.eval (S.point n)) := by
  have hdeg : (1 : ℂ[X]).degree ≤ p.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hp]
    exact_mod_cast Nat.zero_le p.natDegree
  have h := (Polynomial.isBigO_cobounded_of_degree_le hdeg).comp_tendsto S.point_cobounded
  simpa only [Function.comp_def, Polynomial.eval_one] using h

theorem norm_sum_point_eventually_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ‖S.sum (S.point n)‖ := by
  refine Eventually.of_forall fun n => ?_
  have h := Real.one_le_exp (show 0 ≤ (n : ℝ) + 2 by positivity)
  linarith [S.peak_lower n, show (0 : ℝ) ≤ g (n + 2) by positivity]

/-- No nonzero polynomial with polynomial coefficients can annihilate
the witness: its leading term dominates the sum of all other terms. -/
theorem transcendental_sum : Transcendental ℂ[X] S.sum := by
  rw [transcendental_iff]
  intro p hp
  by_contra hne
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hleading := S.one_bigO_polynomial hlc
  have hrel (x : ℕ) :
      (∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (S.point x) * S.sum (S.point x) ^ i) +
      p.leadingCoeff.eval (S.point x) * S.sum (S.point x) ^ p.natDegree = 0 := by
    have h := congrFun hp (S.point x)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa only [Finset.sum_range_succ, Finset.sum_apply, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, Polynomial.algebraMap_pi_self_eq_eval,
      Polynomial.coeff_natDegree] using h
  have hlower :
      (fun x : ℕ => ∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (S.point x) * S.sum (S.point x) ^ i) =o[atTop]
      (fun x : ℕ => p.leadingCoeff.eval (S.point x) *
        S.sum (S.point x) ^ p.natDegree) := by
    apply IsLittleO.fun_sum
    intro i hi
    have hpow : (fun x : ℕ => S.sum (S.point x) ^ (i + 1)) =O[atTop]
        (fun x : ℕ => S.sum (S.point x) ^ p.natDegree) := by
      apply IsBigO.of_bound'
      filter_upwards [S.norm_sum_point_eventually_ge_one] with x hx
      simp only [norm_pow]
      exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi)
    have h₁ : (fun x : ℕ => (p.coeff i).eval (S.point x) *
        S.sum (S.point x) ^ i) =o[atTop]
        (fun x : ℕ => S.sum (S.point x) ^ (i + 1)) := by
      simpa only [pow_succ'] using (S.polynomial_littleO (p.coeff i)).mul_isBigO
        (isBigO_refl (fun x : ℕ => S.sum (S.point x) ^ i) atTop)
    have h₂ : (fun x : ℕ => S.sum (S.point x) ^ p.natDegree) =O[atTop]
        (fun x : ℕ => p.leadingCoeff.eval (S.point x) *
          S.sum (S.point x) ^ p.natDegree) := by
      simpa only [one_mul] using hleading.mul
        (isBigO_refl (fun x : ℕ => S.sum (S.point x) ^ p.natDegree) atTop)
    exact (h₁.trans_isBigO hpow).trans_isBigO h₂
  obtain ⟨C, hC⟩ := hleading.bound
  have hpos : ∀ᶠ x : ℕ in atTop,
      0 < ‖p.leadingCoeff.eval (S.point x) * S.sum (S.point x) ^ p.natDegree‖ := by
    filter_upwards [hC, S.norm_sum_point_eventually_ge_one] with x hx hf
    have hpne : p.leadingCoeff.eval (S.point x) ≠ 0 := by
      intro h
      norm_num [h] at hx
    have hfne : S.sum (S.point x) ≠ 0 := by
      intro h
      norm_num [h] at hf
    exact norm_pos_iff.mpr (mul_ne_zero hpne (pow_ne_zero _ hfne))
  obtain ⟨x, hx⟩ := (hlower.eventuallyLT_norm_of_eventually_pos hpos).exists
  have heq := eq_neg_of_add_eq_zero_left (hrel x)
  rw [heq, norm_neg] at hx
  exact (lt_irrefl _ hx)


end SpikeFamily

/-- A local spike theorem supplies the entire radial-envelope property.
No further analytic existence hypotheses are needed. -/
theorem envelope_of_localized_spikes (h : LocalizedSpikeExistence) :
    DominatingThreshold.HaymanEnvelope := by
  intro g
  obtain ⟨U, ho, hd, hex⟩ := h
  let S : SpikeFamily g :=
    ⟨U, ho, hd, fun n => Classical.choice (hex n _)⟩
  exact ⟨S.sum, S.differentiable_sum, S.transcendental_sum, S.maxModulus_tendsto,
    S.finite_order_on_paths, S.discrete_envelope⟩

/-- The exact lower-bound reduction now assumes only the local spike
existence theorem, rather than the full global Hayman envelope. -/
theorem dominating_of_universal_of_localized_spikes {ι : Type}
    (F : ι → ℝ → ℝ) (hF : DominatingThreshold.UniversalMenu F)
    (h : LocalizedSpikeExistence) :
    DominatingThreshold.Dominating (fun i n => DominatingThreshold.threshold
      (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ)))) :=
  DominatingThreshold.dominating_of_universal F hF (envelope_of_localized_spikes h)

end Erdos514.LocalizedEnvelope
