# One Extension Unlocks Every Later Galois Base Change in Odd Rank

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25318353](https://doi.org/10.5281/zenodo.25318353)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *One Extension Unlocks Every Later Galois Base Change in Odd Rank*.

## Summary

In every odd rank we construct a single infinite totally real tower of odd-degree number fields over `ℚ`, with finite local degrees even in its normal closure, that serves all compatible systems simultaneously: every pure regular totally odd polarized compatible system over any totally real or CM field becomes automorphic on every sufficiently large finite level of the tower, after composition with any further totally real or CM field. For the regular cohomology of smooth projective varieties over a fixed totally real field with fixed bad places in bounded degree, one level works for every variety with no bound on the dimension.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/odd_rank_galois_base_change_v201.pdf` | Frozen `v201` manuscript PDF (29 pages) |
| `paper/odd_rank_galois_base_change.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`GaloisBaseChange`, `51` unconditional `PROVED` + `6` conditional `PROVED GIVEN` = `57` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.19` / full export checked with `nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`51` unconditional `PROVED` + `6` conditional `PROVED GIVEN` = `57` mapped declarations; Theorems A–J kept in paper; `0` custom axioms):** Selected group-theoretic, field-theoretic, linear-algebraic, and numerical steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` (`nanoda 0.4.19`, full export checked with `nanoda 0.4.32`), including Lemma 3.2, the group argument in Lemma 4.1 given the image and commutator hypotheses in a basis diagonalizing conjugation, and the digit and order estimates in Lemma 6.1. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build GaloisBaseChange && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
