# Galois base change in every odd rank after one extension — Lean 4

This folder proves in Lean 4 selected group-theoretic, linear-algebraic and numerical steps of the paper: the
Sylow facts of (3.1), Lemma 3.2, the Legendre-curve facts of §4.1, Lemma 4.1 (the
commutator identity and the group deduction), the numerics of §4.2 and Lemma 4.2, Lemma 6.1's digit and order
bounds with the steps of §§6.2–6.3, the parity and weight arguments of §7.1, the degree and solvability steps
of §7.2, the pairing and weight facts of §8.2, the group steps of §§9.2–9.3, the sign identity of §10.2, the
density bounds of §10.3 and the Chebyshev facts of Corollary J. Only Lean's three standard axioms are used.
Statements with explicit premises prove implications and do not establish those premises. Theorems A–J
themselves are not formalized: they need automorphic representations and Galois representations, which Lean's
library does not provide.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
(some list fewer).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
