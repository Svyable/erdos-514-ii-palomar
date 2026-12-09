module

public import Statement

/-!
# Erdős Problem 514(ii): challenge statement

The statement itself lives in `Statement.lean` (the five definitions plus
`LengthStatement`). This module states the theorem for the Comparator; its
proof is `sorry` by design — the proof is in `Solution.lean`.

See `Statement.lean` for the statement-match discussion: part (ii) as Erdős
stated it is open-ended (no exact rate prescribed); the statement below is the
precise `FormalConjectures` variant `erdos_514.variants.length_bound`,
strengthened from big-O to little-o by the proof.
-/

@[expose] public section

namespace Erdos514.LengthPublication

/-- The 514(ii) length variant, stated for the Comparator. -/
theorem length_variant : LengthStatement := by
  sorry

end Erdos514.LengthPublication
