# Erdős Problem 514(ii): total disk length of a superpolynomial escape path

For every transcendental entire function `f`, a single unit-speed escaping path
has superpolynomial function growth and total length in the open radius-`r`
disk little-o of every positive power of the circle maximum `M_f(r)`. The total
length counts all visits, not merely the first exit.

This is a formalization of the classical short-ascent route of Lewis–Rossi–
Weitsman (1984). **No novelty is claimed.**

## What is proved

`Erdos514.LengthPublication.length_variant` (`Challenge.lean`, proved in
`Solution.lean`): for every transcendental entire function `f`, there is a path
`γ : ℝ → ℂ` that is unit-speed, escapes to infinity, satisfies
`‖f (γ t) / γ t ^ n‖ → ∞` for every `n`, and for every `ε > 0` and `δ > 0`,
eventually `lengthInDisc γ r ≤ δ * maxModulus f r ^ ε`.

## Statement match — read this first

Erdős 514(ii) as stated on [erdosproblems.com/514](https://www.erdosproblems.com/514)
is open-ended: it asks whether the length of the path can be estimated in terms
of `M(r)`, without prescribing an exact asymptotic rate. This entry answers it
by the precise variant formalized in FormalConjectures as
`erdos_514.variants.length_bound` (simultaneous big-O in `M(r)^ε`).
This theorem states the simultaneous little-o form, **equivalent** when the
same path works for every positive exponent. Little-o gives big-O by taking
`δ = 1`. Conversely, big-O at exponent `ε/2` gives little-o at exponent
`ε` on the same path because `M_f(r) → ∞`. No extra asymptotic strength is
claimed. The path, length, and maximum-modulus definitions are the same constructions as Formal Conjectures
Problem 1115 (`eVariationOn` unit speed, volume-of-visit-set length, `iSup`
maximum modulus), so the proved theorem implies the FormalConjectures variant
directly. The full general Lewis–Rossi–Weitsman subharmonic theorem and
514(iii) are **not** part of this registration.

## Provenance

The proof chain was developed in
[Svyable/erdos-514](https://github.com/Svyable/erdos-514) (main `cf5ab59`,
2026-12-08) and is copied here byte-identical except for:

- **Module port:** 7 files gained a `module` header, `public import`s, and an
  `@[expose] public section` (Palomar requires every tracked Lean source to use
  the module system). No statements or proofs changed.
- **Rename:** the root package's `Solution.lean` (the parts-(iii)/cardinal
  solution) is `Erdos514/CardinalSolution.lean` here, with its two importers
  updated, so that this repository's `Solution.lean` can hold the 514(ii)
  proof under the standard Palomar layout. Its content is unchanged.
- **Challenge/Solution split:** `Statement.lean` carries the five definitions
  from the experiment's `LengthStatement.lean` verbatim (Mathlib-only);
  `Challenge.lean` states the theorem (admitted, by design) and `Solution.lean`
  proves it by the closed chain. `Solution.lean` imports `Statement.lean`,
  not `Challenge.lean`, so the two `length_variant` declarations do not clash.
  The experiment's `LengthStatement.lean` / `LengthSolution.lean` are not
  carried over.

The Tau Ceti dependency is pinned to the v4.36.0 release commit
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0` in `lake-manifest.json`. Toolchain:
Lean v4.36.0.

## Build

```sh
lake exe cache get
lake build
lake env lean Audit.lean   # standard-axiom audit (propext, Classical.choice, Quot.sound)
./scripts/verify-comparator.sh
```

## Submission

Submit the fixed snapshot at <https://submit.palomar-registry.org/> (the
maintainer's click). See `formalization.yaml` for the full metadata.
