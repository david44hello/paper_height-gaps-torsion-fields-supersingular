# One Supersingular Prime Suffices for the Height-Gap Conjectures of David and Plessis

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *One Supersingular Prime Suffices for the Height-Gap Conjectures of David and Plessis*.

## Summary

For an abelian variety `A` over a number field `K` with potentially good supersingular reduction at a single finite place `v` (or more generally where a positive power of good-reduction Frobenius lifts to an endomorphism after finite extension), we prove the height-gap form of S. David's conjecture over `K(A_tors)` and both parts of Plessis's conjecture (Néron–Tate and Weil height gaps), persisting over `F = L K^ab(A_tors)` for any Galois extension `L/K` of finite local degree at `v`. Moreover, on every `g`-dimensional abelian variety `B` over `K` (even with bad reduction at `v` and unrelated to `A`), every point `P` of infinite order has Néron–Tate height satisfying `ĥ(P) >= c D^(-8(g+1)^2)` with `D = [F(P) : F]`, and we obtain exponent `8` for the absolute logarithmic Weil height away from zero and roots of unity.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/height_gaps_torsion_fields_supersingular_v1.pdf` | Frozen `v1` manuscript PDF (17 pages) |
| `paper/height_gaps_torsion_fields_supersingular.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`HeightGaps`, `10` unconditional `PROVED` declarations across `15` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`10` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; the main Theorem bounds `(1)` and `(2)` kept in paper):** Selected steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the detection step `(7)`, the amplification count of Section 4.3, the estimate `(14)` for the multiplicative group in Mathlib's Weil height, the deduction of the Weil height bound `(2)` from the local alternatives of Sections 5.3 and 6.3, and the exponent computations of Sections 7.4 and 8.1. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
