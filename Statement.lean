module

public import Mathlib

/-!
# Erdős Problem 514(ii): length statement definitions

The five definitions below are the surface a reader should audit. They import
only Mathlib. `Challenge.lean` states the theorem (with a `sorry`, by design);
`Solution.lean` proves the same theorem from the closed chain.

[erdosproblems.com/514](https://www.erdosproblems.com/514) asks, for a transcendental
entire function `f`:

1. (i) Does there exist a path `L` so that `|f(z)/z^n| → ∞` as `z → ∞` along `L`,
   for every `n`? (Boas proved this.)
2. (ii) Can the length of this path be estimated in terms of
   `M(r) = max_{|z|=r} |f(z)|`? Does there exist a path along which `|f(z)|`
   tends to `∞` faster than a fixed function of `M(r)` (such as `M(r)^ε`)?

Part (ii) as stated is open-ended: it prescribes no exact asymptotic rate. The
statement below is the precise variant formalized in
`FormalConjectures` (`erdos_514.variants.length_bound`, Sven's PR #8514): one
unit-speed escaping path, with superpolynomial growth, whose total length inside
the open disk of radius `r` — counting every return, not merely the first exit —
is `O(M(r)^ε)` for each `ε > 0`. The theorem uses the equivalent simultaneous
little-o form: for every `δ > 0`, eventually the length is at most
`δ * M(r)^ε`. Little-o gives big-O by taking `δ = 1`; conversely, the same
path's big-O bound at `ε/2` gives little-o at `ε`, since `M_f(r) → ∞`.
The path, length, and
maximum-modulus conventions are the same constructions as Formal Conjectures
Problem 1115 (`eVariationOn` unit speed, volume-of-visit-set length, `iSup`
maximum modulus).

This is a formalization of the classical short-ascent route of Lewis–Rossi–
Weitsman (1984); no novelty is claimed.
-/

@[expose] public section

open Filter Set MeasureTheory Polynomial
open scoped ENNReal Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.LengthPublication

/-- `γ` is a path to infinity: it is continuous and `‖γ(t)‖ → ∞` as `t → ∞`.
Only the behaviour of `γ` as `t → ∞` matters. -/
def Escape (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop

/-- `γ` is parametrized by arc length: the variation on every nonnegative
interval equals the elapsed time. -/
def UnitSpeed (γ : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a)

/-- The maximum modulus `M(r) = max_{|z|=r} |f(z)|`. -/
noncomputable def CircleMaximum (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

/-- Total time the path spends inside the open disk of radius `r`, counting
every return. -/
noncomputable def TotalDiskLength (γ : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

/-- **Erdős 514(ii)** (length variant): for every transcendental entire function
there is a single unit-speed escaping path with superpolynomial growth whose
total disk length is little-o of every positive power of the maximum modulus.
This is the equivalent simultaneous little-o formulation of
`FormalConjectures` variant `erdos_514.variants.length_bound` (simultaneous
big-O on one path for every positive exponent). -/
def LengthStatement : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ Escape γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        TotalDiskLength γ r ≤ ENNReal.ofReal (δ * CircleMaximum f r ^ ε)

end Erdos514.LengthPublication
