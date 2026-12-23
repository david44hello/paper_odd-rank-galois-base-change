# One Extension Unlocks Every Later Galois Base Change in Odd Rank

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2
**Permanent record:** https://mathpreprints.org/REHPX.GOYUE
**Zenodo DOI (v2):** https://doi.org/10.5281/zenodo.25548877
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25318353
**Hexagon preprint:** https://hexagonmath.org/2612.03313
**Timestamp proofs:** https://github.com/david44hello/paper_odd-rank-galois-base-change/tree/main/timestamps

[Read the v2 paper](paper/odd_rank_galois_base_change_v2.pdf) · [v2 LaTeX source](paper/odd_rank_galois_base_change_v2.tex)

## Abstract

Potential automorphy theorems make a Galois representation automorphic after some finite extension, but by themselves they give nothing over fields chosen later. We show that in odd rank one extension, fixed in advance, serves all later Galois fields. Let F be a totally real field. For every regular algebraic essentially self-dual cuspidal representation of odd rank over F we construct a totally real field B of odd degree over Q such that the representation has strong cuspidal base change to every totally real or CM Galois extension of FB, with no restriction on degree, Galois group or ramification. For any prescribed bound on the 2-part of the degree, all nonnormal such extensions can be included as well. The same holds for pure regular totally odd polarized compatible systems of odd rank with an irreducible member. The key new input is residual irreducibility over the compositum of all CM fields, at a positive density of primes. In every rank we build one infinite totally real tower of odd-degree fields over Q, with finite local degrees even in its normal closure, that works for all systems at once. Every pure regular totally odd polarized compatible system over any totally real or CM field is automorphic on every sufficiently large finite level of the tower, after composition with any further totally real or CM field. For the regular cohomology of smooth projective varieties over a fixed totally real field with fixed bad places, in bounded degree, one level works for every variety, with no bound on the dimension. We also preserve full adelic images, construct nonnormal fields of mixed signature with prescribed solvable stabilizers, prove completed Rankin–Selberg functional equations against native cusps of every rank, and determine the first two moments of normalized Frobenius traces in finite classes over the original fields.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_odd-rank-galois-base-change/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.19; full export checked separately with `nanoda` 0.4.32). All 57 checked statements (selected algebraic, group-theoretic, and numerical steps including Lemma 3.2, the group argument in Lemma 4.1 given the image and commutator hypotheses in a basis diagonalizing conjugation, the eigenvalue step in Section 7.1 given the intertwining operator, and the digit and order estimates in Lemma 6.1) are proved under their displayed hypotheses using only Lean's three standard axioms; the block-scaling construction of the intertwining operator in Section 7.1 is not formalized. The main results Theorems A–J are not formalized in Lean as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:20:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
