module

public import Statement
public import TauL15End

/-!
# Erdős Problem 514(ii): proof

The single declaration below has the same name and statement as its counterpart
in `Statement.lean` (stated as a theorem in `Challenge.lean`). The proof is the closed chain
`Erdos514.ShortAscent.erdos514_ii_of_sublevel` (root package, Mathlib-only)
applied to Tau Ceti's `sublevelSimplyConnected` (roadmap L15): a formalization
of the Lewis–Rossi–Weitsman (1984) short-ascent route. No novelty is claimed.
-/

@[expose] public section

namespace Erdos514.LengthPublication

/-- **Erdős 514(ii)** (length variant), with no remaining hypotheses. -/
theorem length_variant : LengthStatement :=
  Erdos514.TauL15.erdos514_ii

#print axioms length_variant

end Erdos514.LengthPublication
