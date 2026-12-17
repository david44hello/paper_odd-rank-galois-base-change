# What to read

This folder proves in Lean 4 selected group-theoretic, linear-algebraic and numerical steps of the paper
*Galois base change in every odd rank after one extension and a universal tower for regular polarized
motives*. Each result is listed with its place in the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements
are in `GaloisBaseChange/Paper/Statements.lean`; the definitions they use are in
`GaloisBaseChange/Defs/Core.lean`.

## What is proved

Every one of the 57 declarations in `Paper/Statements.lean` is proved. Only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) are used; some results use fewer.

- **The net twist (§2.3).** `(ab−1−w)/2 + (1−ab)/2 = −w/2`.
- **The Sylow fixed field (§3.2, (3.1)).** A Sylow two-subgroup of `S_a` has odd index; for `a ≥ 5` its normal
  core is trivial; every group embedding into it is solvable.
- **Lemma 3.2 (§3.3).** For finite Galois extensions `K`, `M`, `R` of `ℚ` inside one field, with
  `Gal(K/ℚ) ≅ S_a`, `a ≥ 5`, the sign field of `K` inside `M` and `[R:ℚ] < |A_a|`: `R ∩ MK = R ∩ M`, so adjoining
  `K` to `M` leaves the image on `R` unchanged. Also the group form behind it and the normal subgroups of
  `S_a` for `a ≥ 5`.
- **The auxiliary elliptic curve (§4.1).** The discriminant and `c₄` of the Legendre curve, their valuations at
  a valuation-one prime, the rational tangents at the node for `q ≡ 1 mod 4`, the vanishing of the
  quadratic-character sum of `x(x−1)(x−λ)` over `𝔽_s` for `λ ≡ −1 mod s` and a prime `s ≡ 3 mod 4` (trace zero),
  the absence of an invariant line for a matrix with characteristic polynomial `X² + s` when `−s` is a nonsquare
  modulo `ℓ`, and the existence of the primes `s` and of the parameter `λ` (Chinese remainder theorem and
  Dirichlet's theorem, from Lean's library).
- **Lemma 4.1 (§4.1).** The identity `[u(x), diag(1,−1)] = u(2x)` for both root groups, and the group deduction
  that the image of the subgroup contains `SL₂`.
- **The numerics of §4.2 and Lemma 4.2.** Parity and invertibility for the symmetric pairing, distinct weights
  modulo `q`, units among the raising and lowering coefficients, and interpolation in degree below `q`.
- **§5.1.** The values with exponents `2` and `−2` are distinct.
- **Lemma 6.1 and §§6.2–6.3.** The digit bound, uniqueness of digits, the order bound
  `C · order ≥ p − 1`, the order after restriction, the strict gap `n < o′`, and the consequences of (1.1).
- **§7.1.** Given that its absolute value is at most one, the trace of an involution in odd dimension is `±1`;
  multiplicity one, odd constituent dimensions,
  the middle weight and the single constituent, the eigenvalue partner of a block cycle, and the absence of a
  quadratic self-twist in odd rank.
- **§7.2.** The involution in a cyclic group, the two-part degree of the fields `C_p`, the degree argument of
  part 2, and solvability of the relevant Galois groups.
- **§8.2.** The hyperbolic pairing, the rank bound, the trace bound, the labels of the primitive exterior
  square, and distinct weights of symmetric powers.
- **§§9.2–9.3.** Unipotent elements of order prime to the characteristic, iterated commutators along a
  subnormal chain, the odd permutation in a Sylow two-subgroup and `A_N H = S_N`.
- **§10.2.** The sign of a block cycle and the sign identity.
- **§10.3.** The finite-stage density bounds for the tail `|x| > t` and for the signs of real traces, and the
  passage to the lower density of the tail `|x| > t`.
- **Corollary J (§10.4).** `C_m(2 cos θ) · sin θ = sin((m+1)θ)` for every `θ`, and the orthonormality of the
  `C_m` for the semicircle law.

## What each result takes as given

Several statements are stated for abstract groups, matrices or numbers; Lean proves that their hypotheses
imply the conclusion, and does not prove the hypotheses for the fields of the paper.

- `lemma_3_2_group_form`: the hypotheses are that `f` maps onto `S_a` with `a ≥ 5`, that `|Q| < |A_a|`, and that
  `A` is normal with `f(A) ⊆ A_a`. `G` plays the Galois group, `f` the restriction to `K`, `g` the restriction to
  `R` and `A` the subgroup fixing `M`. The statement for fields, `lemma_3_2_fields`, is proved from it.
- `lemma_4_1_residual_image`: the hypotheses that the image of `G` contains `SL₂`, that a complex conjugation
  has matrix `diag(1,−1)`, and that the subgroup contains every commutator with it.
- `sec5_1_values_distinct`: the value of the character is `≠ 1` and has odd order after reduction.
- `sec7_1_block_cycle_eigenvalues`: an injective operator `D` with `T D = ζ D T`; the construction of `D` by
  scaling the blocks is not formalized.
- `sec6_2_order_exceeds_rank`, `sec7_2_part2_degree_argument`, `sec10_3_lower_density`: the numerical
  inputs named in each statement.

## Not formalized

Theorems A–J, Lemmas 2.1 and 3.1, Propositions 4.3 and 5.1, and Theorem 7.1 are not formalized. They rest on
automorphic representations, compatible systems of Galois representations, potential automorphy theorems and
the Moret-Bailly and Hilbert irreducibility theorems, which Lean's library does not provide.

## How the release was checked

- The library was built from an empty build directory with Lean 4.35.0 and Mathlib v4.35.0. `#print axioms`
  for each of the 57 results lists only `propext`, `Classical.choice` and `Quot.sound` (some list fewer).
- Lean's kernel rechecked all 11 modules that contain declarations; the root module only imports them.
- One export of the whole library (192 declarations with all their dependencies) passed seven checker
  runs: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche and con-ron in verified mode, the
  NanoDa 0.4.19 bundled with `lake comparator`, and NanoDa 0.4.32.
- `lake comparator`, standard and with `--paranoid`, reported "Your solution is okay!" for all 57 statements
  in `../comparator/`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
