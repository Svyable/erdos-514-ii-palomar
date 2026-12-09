module

public import Erdos514.ShortAscentAssembly
public import TauL15

@[expose] public section

/-!
# Erdős 514(ii) with roadmap L15 discharged by Tau Ceti v4.36.0

Isolated experiment: the root package's chain `Erdos514.ShortAscent.erdos514_ii_of_sublevel`,
compiled with this package's toolchain, applied to `Erdos514.TauL15.sublevelSimplyConnected`.
This is a formalisation of the Lewis–Rossi–Weitsman (1984) theorem's route recorded in
`research/514ii-ROADMAP.md`; no novelty is claimed.
-/

open Filter Polynomial

attribute [local instance] Polynomial.algebraPi

namespace Erdos514.TauL15

/-- The root definition and the verbatim copy used in `TauL15` agree. -/
theorem sublevelSimplyConnected_root : Erdos514.ShortAscent.SublevelSimplyConnected :=
  sublevelSimplyConnected

/-- **Erdős 514(ii)** (length variant), with no remaining hypotheses: the conclusion of
`Erdos514.ShortAscent.erdos514_ii_of_sublevel`. -/
theorem erdos514_ii :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, PathLength.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          PathLength.lengthInDisc γ r ≤
            ENNReal.ofReal (δ * maxModulus f r ^ ε) :=
  Erdos514.ShortAscent.erdos514_ii_of_sublevel sublevelSimplyConnected_root

end Erdos514.TauL15
