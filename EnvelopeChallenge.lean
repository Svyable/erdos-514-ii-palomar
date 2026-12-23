module

public import Mathlib

/-!
# Erdős Problem 514(ii): challenge statement

Self-contained by design: Palomar's canonical build compiles this file
standalone against the dependency packages only, so it must not import any
repo-local module. The previous version imported `Statement`; that failed
Palomar mechanical verification (submission 57ea842, run 48216040374) with
`unknown module prefix 'Statement'`. The five definitions below are verbatim
the ones in `Statement.lean`, which `Solution.lean` imports; the theorem
statement is byte-identical to the previous submission.

See `Statement.lean` for the statement-match discussion: part (ii) as Erdős
stated it is open-ended (no exact rate prescribed); the statement below uses
the simultaneous little-o form of the `FormalConjectures` variant
`erdos_514.variants.length_bound` (simultaneous big-O). They are equivalent
when one path works for every positive exponent: little-o implies big-O by
taking `δ = 1`; big-O at `ε/2` implies little-o at `ε` because the maximum
modulus tends to infinity. No stronger asymptotic rate is claimed.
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

def EnvelopePositive (H : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < H x

def PowerLowerBound (H : ℝ → ℝ) : Prop :=
  ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x

def UniversalBigO (H : ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      TotalDiskLength γ r ≤ ENNReal.ofReal (C * H (CircleMaximum f r))

def UniversalLittleO (H : ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ Escape γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        TotalDiskLength γ r ≤ ENNReal.ofReal (δ * H (CircleMaximum f r))

def LogPowerLowerBound (H : ℝ → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ x : ℝ in atTop, 0 < H x ∧ α * Real.log x ≤ Real.log (H x)

theorem theoremA (H : ℝ → ℝ) (hHpos : EnvelopePositive H) :
    (UniversalBigO H ↔ PowerLowerBound H) ∧ (UniversalLittleO H ↔ PowerLowerBound H) ∧
      (LogPowerLowerBound H ↔ PowerLowerBound H) := by
  sorry

end Erdos514.LengthPublication
