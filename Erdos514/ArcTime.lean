module

public import Erdos514.CardinalSolution
public import Erdos514.PathLength

/-! Independent growth and scalar estimates for the short-ascent route to
514(ii). The existing verified part-(i) path supplies the global radial
growth input; it is not used as a quantitative length certificate. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.ArcTime

/-- The tail of a continuous escaping path meets every sufficiently large
circle. No rectifiability or restriction on earlier visits is needed. -/
theorem tail_hits_circle {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ)
    (T : ℝ) {r : ℝ} (hr : ‖γ T‖ ≤ r) :
    ∃ t : ℝ, T ≤ t ∧ ‖γ t‖ = r := by
  obtain ⟨s, hs, hsR⟩ := ((eventually_ge_atTop T).and
    (hγ.2.eventually_ge_atTop r)).exists
  have himg : IsPreconnected ((fun t : ℝ => ‖γ t‖) '' Ici T) :=
    isPreconnected_Ici.image _ hγ.1.norm.continuousOn
  have hsub := himg.Icc_subset
    (Set.mem_image_of_mem (fun t : ℝ => ‖γ t‖) (show T ∈ Ici T from le_rfl))
    (Set.mem_image_of_mem (fun t : ℝ => ‖γ t‖) (show s ∈ Ici T from hs))
  obtain ⟨t, ht, heq⟩ := hsub ⟨hr, hsR⟩
  exact ⟨t, ht, heq⟩

/-- Part (i), already proved unconditionally, implies the required global
lower bound at EVERY sufficiently large radius, not merely a subsequence. -/
theorem eventual_pow_le_maxModulus {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, r ^ n ≤ maxModulus f r := by
  obtain ⟨γ, hγ, hg, _⟩ := adaptive_comparison f hf ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hg n).eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (max 1 ‖γ T‖)] with r hr
  obtain ⟨t, htT, htr⟩ := tail_hits_circle hγ T ((le_max_right _ _).trans hr)
  have hrp : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hp : 0 < ‖γ t‖ ^ n := by rw [htr]; positivity
  have hq := hT t htT
  rw [norm_div, norm_pow, one_le_div hp] at hq
  rw [htr] at hq
  exact hq.trans (PathLength.norm_le_maxModulus_disk hf hrp htr.le)

/-- Exponentially small inverse-radius scale. At level exp(b*s), radii
exp(η*s) suffice eventually for every fixed positive η. -/
theorem eventual_exp_le_maxModulus {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, Real.exp (b * s) ≤ maxModulus f (Real.exp (η * s)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (b / η)
  have hnη : b ≤ (n : ℝ) * η := (div_le_iff₀ hη).1 hn
  have hscale : Tendsto (fun s : ℝ => Real.exp (η * s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)
  filter_upwards [hscale.eventually (eventual_pow_le_maxModulus hf ht n),
    eventually_ge_atTop (0 : ℝ)] with s hs hs0
  calc
    Real.exp (b * s) ≤ Real.exp ((n : ℝ) * (η * s)) := by
      apply Real.exp_le_exp.mpr
      calc
        b * s ≤ ((n : ℝ) * η) * s := mul_le_mul_of_nonneg_right hnη hs0
        _ = _ := by ring
    _ = Real.exp (η * s) ^ n := by rw [Real.exp_nat_mul]
    _ ≤ _ := hs

/-- A geometric majorant for a nonnegative scalar recurrence. Its forcing
term has a common nondecreasing envelope E. The constant absorbs the initial
value. No complex analysis or path-length theory occurs in this step. -/
theorem recurrence_majorant {S R E : ℕ → ℝ} {A C K Q B : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hQ : 1 ≤ Q)
    (hAQ : A + C * K ≤ Q) (hB : 1 ≤ B)
    (hE : Monotone E) (hE1 : ∀ n, 1 ≤ E n)
    (hR : ∀ n, R n ≤ K * E n)
    (hS0 : S 0 ≤ B)
    (hstep : ∀ n, S (n+1) ≤ A * S n + C * R n) :
    ∀ n, S n ≤ B * Q ^ n * E n := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    exact hS0.trans (le_mul_of_one_le_right (zero_le_one.trans hB) (hE1 0))
  | succ n ih =>
    have hQn : 1 ≤ Q ^ n := one_le_pow₀ hQ
    have hBQ : 1 ≤ B * Q ^ n := by
      calc
        1 ≤ B := hB
        _ ≤ B * Q ^ n := le_mul_of_one_le_right (zero_le_one.trans hB) hQn
    have hEn : 0 ≤ E n := zero_le_one.trans (hE1 n)
    have hbase : 0 ≤ B * Q ^ n * E n := by positivity
    calc
      S (n+1) ≤ A * S n + C * R n := hstep n
      _ ≤ A * (B * Q ^ n * E n) + C * (K * E n) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hA)
          (mul_le_mul_of_nonneg_left (hR n) hC)
      _ ≤ A * (B * Q ^ n * E n) + (C * K) * (B * Q ^ n * E n) := by
        have hforce : C * (K * E n) ≤ (C * K) * (B * Q ^ n * E n) := by
          calc
            C * (K * E n) = (C * K) * E n := by ring
            _ ≤ (C * K) * (B * Q ^ n * E n) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEn hBQ) (mul_nonneg hC hK)
        exact add_le_add le_rfl hforce
      _ = (A + C * K) * (B * Q ^ n * E n) := by ring
      _ ≤ Q * (B * Q ^ n * E n) := mul_le_mul_of_nonneg_right hAQ hbase
      _ = B * Q ^ (n+1) * E n := by rw [pow_succ]; ring
      _ ≤ B * Q ^ (n+1) * E (n+1) :=
        mul_le_mul_of_nonneg_left (hE (Nat.le_succ n)) (by positivity)

/-- Quadratic levels suffice: they eventually have arbitrarily small
multiplicative increments, while dominating the linear overhead in the
logarithm of a geometric recurrence. -/
def squareLevel (N n : ℕ) : ℝ := ((n : ℝ) + N + 1) ^ 2

theorem squareLevel_pos (N n : ℕ) : 0 < squareLevel N n := by
  unfold squareLevel
  positivity

theorem squareLevel_mono (N : ℕ) : Monotone (squareLevel N) := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold squareLevel
  apply pow_le_pow_left₀ (by positivity)
  linarith

/-- By choosing a sufficiently large offset, consecutive levels have
ratio at most any prescribed b>1, at every index. -/
theorem squareLevel_step {b : ℝ} (hb : 1 < b) :
    ∃ N : ℕ, ∀ n : ℕ, squareLevel N (n+1) ≤ b * squareLevel N n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / (b - 1))
  refine ⟨N, fun n => ?_⟩
  have hd : 0 < b - 1 := by linarith
  have hN' : 3 ≤ (N : ℝ) * (b - 1) := (div_le_iff₀ hd).1 hN
  let x : ℝ := (n : ℝ) + N + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) N]
  have hNx : (N : ℝ) ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx' : 3 ≤ (b - 1) * x := by
    calc
      3 ≤ (N : ℝ) * (b - 1) := hN'
      _ ≤ x * (b - 1) := mul_le_mul_of_nonneg_right hNx hd.le
      _ = _ := mul_comm _ _
  have hmul := mul_le_mul_of_nonneg_right hx' (zero_le_one.trans hx)
  unfold squareLevel
  push_cast
  change ((n : ℝ) + 1 + N + 1) ^ 2 ≤ b * x ^ 2
  rw [show (n : ℝ) + 1 + N + 1 = x + 1 by dsimp [x]; ring]
  nlinarith

/-- Absorb the entire geometric overhead into an arbitrarily small
exponential of the current quadratic level. The next level can be
bounded by b times the current level, as in the short-ascent step. -/
theorem squareLevel_absorb {B Q : ℝ} (hB : 1 ≤ B) (hQ : 1 ≤ Q)
    {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, B * Q ^ (n+1) ≤ Real.exp (η * squareLevel N n) := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  obtain ⟨m, hm⟩ := exists_nat_ge ((Real.log B + Real.log Q) / η)
  have hm' : Real.log B + Real.log Q ≤ (m : ℝ) * η :=
    (div_le_iff₀ hη).1 hm
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hx : (n : ℝ) + 1 ≤ (n : ℝ) + N + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hlin : Real.log B + Real.log Q ≤ η * ((n : ℝ) + 1) := by
    calc
      _ ≤ (m : ℝ) * η := hm'
      _ ≤ ((n : ℝ) + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := mul_comm _ _
  have hmul := mul_le_mul_of_nonneg_right hlin (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ squareLevel N n := by
    unfold squareLevel
    exact pow_le_pow_left₀ (by positivity) hx 2
  calc
    B * Q ^ (n+1) = Real.exp (Real.log B + ((n : ℝ) + 1) * Real.log Q) := by
      rw [Real.exp_add, Real.exp_log hBpos, ← Nat.cast_succ, Real.exp_nat_mul,
        Real.exp_log hQpos]
    _ ≤ Real.exp (η * squareLevel N n) := by
      apply Real.exp_le_exp.mpr
      have hsq' := mul_le_mul_of_nonneg_left hsq hη.le
      nlinarith

end Erdos514.ArcTime
