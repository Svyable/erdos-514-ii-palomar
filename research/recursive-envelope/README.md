# Prove the finite branching slack seam

`slackSpider_finite` shows that one shared witness satisfies all incoming and outgoing tail obligations exactly when all crossing pairs pass. The pointwise maximum of the incoming lower bounds is the least witness. Sibling obligations do not add slack. The zero/one control proves that skipping one crossing pair can falsely approve the splice. The standalone file isolates the arithmetic interface from the parent project. It does not repair pending Mathlib elaboration on #9 or prove that this arithmetic witness lifts to the analytic #514(ii) problem.

Pin: Lean 4.36.0, using only core modules. From this directory: `lean -DwarningAsError=true -o FiniteSlackSpider.olean FiniteSlackSpider.lean && LEAN_PATH=. leanchecker FiniteSlackSpider`. Both passed before pushing. Three new declarations audited, only propext and Quot.sound. No full-repository CI claim.
