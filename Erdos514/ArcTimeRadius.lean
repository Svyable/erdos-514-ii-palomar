module

public import Erdos514.ArcTime

/-! A single radius-selection function for all positive exponential scales.
Choosing the least admissible natural-number radius avoids a real infimum,
attainment of a radial minimum, and a separate diagonal construction. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.ArcTime

/-- Monotonicity on positive radii follows directly from the existing
disk maximum-modulus bound. -/
theorem maxModulus_mono_pos {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r R : ℝ} (hr : 0 < r) (h : r ≤ R) :
    maxModulus f r ≤ maxModulus f R := by
  haveI : Nonempty {z : ℂ // ‖z‖ = r} :=
    ⟨⟨(r : ℂ), by simp [Complex.norm_real, abs_of_nonneg hr.le]⟩⟩
  unfold maxModulus at *
  apply ciSup_le
  intro z
  exact PathLength.norm_le_maxModulus_disk hf (hr.trans_le h) (z.property.trans_le h)

/-- Every desired modulus level is reached by some positive integer radius. -/
theorem exists_integer_radius {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) (a : ℝ) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ a ≤ maxModulus f m := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventual_pow_le_maxModulus hf ht 1)
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max T a))
  have hmT : T ≤ (m : ℝ) := (le_max_left T a).trans ((le_max_right 1 (max T a)).trans hm)
  have hma : a ≤ (m : ℝ) := (le_max_right T a).trans ((le_max_right 1 (max T a)).trans hm)
  have hval := hT (m : ℝ) hmT
  rw [pow_one] at hval
  exact ⟨m, (le_max_left 1 (max T a)).trans hm, hma.trans hval⟩

/-- The same radius function R works for every positive eta. The radius
achieves the desired level exp(b*s), and eventually R(s)<=exp(eta*s).
No growth regularity of R is needed. -/
theorem exists_uniform_inverse_radius {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) (b : ℝ) :
    ∃ R : ℝ → ℝ,
      (∀ s : ℝ, 1 ≤ R s ∧ Real.exp (b*s) ≤ maxModulus f (R s)) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ s : ℝ in atTop, R s ≤ Real.exp (η*s) := by
  classical
  let Rn : ℝ → ℕ := fun s => Nat.find (exists_integer_radius hf ht (Real.exp (b*s)))
  have hRn (s : ℝ) : 1 ≤ (Rn s : ℝ) ∧ Real.exp (b*s) ≤ maxModulus f (Rn s) :=
    Nat.find_spec (exists_integer_radius hf ht (Real.exp (b*s)))
  refine ⟨fun s => (Rn s : ℝ), hRn, ?_⟩
  intro η hη
  have hhalf : 0 < η / 2 := by linarith
  have hscale : Tendsto (fun s : ℝ => Real.exp ((η/2)*s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hhalf)
  filter_upwards [eventual_exp_le_maxModulus hf ht b hhalf,
    hscale.eventually_ge_atTop 2] with s hs hs2
  let x := Real.exp ((η/2)*s)
  let m : ℕ := ⌈x⌉₊
  have hx : 0 < x := Real.exp_pos _
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ (m : ℝ) := by change 2 ≤ x at hs2; linarith
  have hmval : Real.exp (b*s) ≤ maxModulus f m :=
    hs.trans (maxModulus_mono_pos hf hx hxm)
  have hmin : Rn s ≤ m :=
    Nat.find_min' (exists_integer_radius hf ht (Real.exp (b*s))) ⟨hm1, hmval⟩
  have hmin' : (Rn s : ℝ) ≤ m := by exact_mod_cast hmin
  have hmup : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hxsq : x+1 ≤ x^2 := by
    change 2 ≤ x at hs2
    nlinarith [sq_nonneg (x-2)]
  calc
    (Rn s : ℝ) ≤ m := hmin'
    _ ≤ x+1 := hmup.le
    _ ≤ x^2 := hxsq
    _ = Real.exp (η*s) := by
      dsimp [x]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

/-- The finite prefix can be absorbed into a single multiplicative constant.
This makes eventual bounds usable in the all-index scalar recurrence. -/
theorem uniform_envelope_of_eventual {R E : ℕ → ℝ}
    (hE : ∀ n, 1 ≤ E n) (hR : ∀ᶠ n in atTop, R n ≤ E n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, R n ≤ K * E n := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hR
  have hfinite : (R '' Iio m).Finite := (Set.finite_Iio m).image R
  obtain ⟨K₀, hK₀⟩ := hfinite.bddAbove
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, fun n => ?_⟩
  by_cases hn : m ≤ n
  · exact (hm n hn).trans (le_mul_of_one_le_left (zero_le_one.trans (hE n)) hK)
  · have hsmall : R n ≤ K₀ := hK₀ ⟨n, lt_of_not_ge hn, rfl⟩
    exact hsmall.trans ((le_max_right 1 K₀).trans
      (le_mul_of_one_le_right (zero_le_one.trans hK) (hE n)))

/-- Quadratic levels diverge; the proof uses an explicit natural threshold. -/
theorem squareLevel_tendsto (N : ℕ) : Tendsto (squareLevel N) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge a
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  unfold squareLevel
  nlinarith [sq_nonneg ((n : ℝ) + N)]

/-- A common radius sequence for the prescribed quadratic levels. The
successive-level bound determines which modulus is required at each stage. -/
theorem exists_square_radii {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) {b : ℝ} (N : ℕ)
    (hstep : ∀ n, squareLevel N (n+1) ≤ b * squareLevel N n) :
    ∃ R : ℕ → ℝ,
      (∀ n, 1 ≤ R n ∧ Real.exp (squareLevel N (n+1)) ≤ maxModulus f (R n)) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, R n ≤ Real.exp (η * squareLevel N n) := by
  obtain ⟨ρ, hρ, hscale⟩ := exists_uniform_inverse_radius hf ht b
  refine ⟨fun n => ρ (squareLevel N n), ?_, ?_⟩
  · intro n
    exact ⟨(hρ _).1, (Real.exp_le_exp.mpr (hstep n)).trans (hρ _).2⟩
  · intro η hη
    exact (squareLevel_tendsto N).eventually (hscale η hη)

/-- The entire scalar overhead is subexponential in the current level.
This is the quantitative conclusion needed from the recurrence in the
analytic path construction. It allows the constants to depend on eta,
but the radius and accumulated-length sequences are fixed first. -/
theorem squareLevel_recurrence_subexp {S R : ℕ → ℝ} {A C b : ℝ} (N : ℕ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hb : 1 < b)
    (hlevel : ∀ n, squareLevel N (n+1) ≤ b * squareLevel N n)
    (hR : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, R n ≤ Real.exp (η * squareLevel N n))
    (hstep : ∀ n, S (n+1) ≤ A * S n + C * R n) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, S (n+1) ≤ Real.exp (η * squareLevel N n) := by
  intro η hη
  let θ := η / (1+b)
  have hb' : 0 < 1+b := by linarith
  have hθ : 0 < θ := div_pos hη hb'
  let E : ℕ → ℝ := fun n => Real.exp (θ * squareLevel N n)
  have hE1 : ∀ n, 1 ≤ E n := fun n => by
    dsimp [E]
    exact Real.one_le_exp (mul_nonneg hθ.le (squareLevel_pos N n).le)
  have hEm : Monotone E := fun i j hij => by
    dsimp [E]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (squareLevel_mono N hij) hθ.le)
  obtain ⟨K, hK, hRE⟩ := uniform_envelope_of_eventual hE1 (hR θ hθ)
  let B := max 1 (S 0)
  let Q := max 1 (A+C*K)
  have hB : 1 ≤ B := le_max_left _ _
  have hQ : 1 ≤ Q := le_max_left _ _
  have hmajor : ∀ n, S n ≤ B * Q^n * E n :=
    recurrence_majorant hA hC (zero_le_one.trans hK) hQ
      (le_max_right _ _) hB hEm hE1 hRE (le_max_right _ _) hstep
  filter_upwards [squareLevel_absorb hB hQ hθ N] with n hn
  calc
    S (n+1) ≤ B * Q^(n+1) * E (n+1) := hmajor _
    _ ≤ Real.exp (θ * squareLevel N n) * E (n+1) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = Real.exp (θ * squareLevel N n + θ * squareLevel N (n+1)) := by
      dsimp [E]
      rw [Real.exp_add]
    _ ≤ Real.exp (η * squareLevel N n) := by
      apply Real.exp_le_exp.mpr
      calc
        θ * squareLevel N n + θ * squareLevel N (n+1) ≤
            θ * squareLevel N n + θ * (b * squareLevel N n) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlevel n) hθ.le)
        _ = (θ * (1+b)) * squareLevel N n := by ring
        _ = η * squareLevel N n := by
          rw [show θ * (1+b) = η from div_mul_cancel₀ η hb'.ne']

end Erdos514.ArcTime
