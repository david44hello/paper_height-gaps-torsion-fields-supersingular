# One Supersingular Prime Suffices for the Height-Gap Conjectures of David and Plessis

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/KBVOW.OTWFU  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567820  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25322098  
**Hexagon:** https://hexagonmath.org/2612.03679  

## Summary

For an abelian variety `A` over a number field `K` with potentially good supersingular reduction at a single finite place `v` (or more generally a Frobenius power lifting to an endomorphism after finite extension), we prove David's Néron–Tate height-gap conjecture and Plessis's Weil height-gap conjecture over `F = L K^ab(A_tors)` for any Galois extension `L/K` of finite local degree at `v`. On every `g`-dimensional abelian variety `B` over `K`, every point `P` of infinite order has Néron–Tate height `ĥ(P) >= c D^(−8(g+1)^2)` with `D = [F(P) : F]`, and we obtain exponent `8` for the absolute logarithmic Weil height away from zero and roots of unity.

## Repository Contents

- `paper/height_gaps_torsion_fields_supersingular_v2.pdf` — Frozen `v2` manuscript PDF (17 pages).
- `paper/height_gaps_torsion_fields_supersingular_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_height-gaps-torsion-fields-supersingular/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_height-gaps-torsion-fields-supersingular/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_height-gaps-torsion-fields-supersingular/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 4 of 10 checked statements are proved unconditionally (the orbit-class cardinality and nonvanishing bound (6) in Section 3.2, the detection step (7) in Section 3.3, invertibility of the Frobenius polynomial on the orbit span in Section 6.2, and the multiplicative Weil-height estimate (14) in Section 7.1), and 6 (the amplification count of Section 4.3, the nonunit Weil-height lower bound of Section 6.3, the determinant-to-height deduction of (14) in Section 7.4, and the exponent deductions of (1), (2), and the Weil-height form of (2) in Section 8.1) are proved from unformalized paper estimates established in Sections 4.3, 5.3, 6.1–6.3, and 7.1–7.4 of this paper (the depth recursion (10), local valuation/ramification bounds, evaluation determinant inequalities, and local alternatives (12)–(14)), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The main Theorem bounds (1) and (2), abelian varieties, Néron–Tate heights, higher ramification groups, p-adic Hodge theory, crystalline comparison, Raynaud uniformization, and the construction of the invariant-norm space are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:51:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
