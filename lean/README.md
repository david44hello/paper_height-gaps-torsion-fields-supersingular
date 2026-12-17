# Lean proofs: steps of the proof of height gaps over torsion fields at one supersingular place

This folder proves in Lean 4 selected self-contained steps of the paper's proofs that Lean's mathematical library (Mathlib) can state: the counting and detection steps of Section 3 (the pair-difference set and equation (7)), the amplification count of Section 4.3, the invertibility of `f(φ)` in Section 6.2, the estimate (14) for the multiplicative group with the absolute logarithmic Weil height, the passage from the determinant inequality of Section 7.4 to (14), the computations of Section 8.1 that turn the local estimates into the exponents of (1) and (2), and, for the multiplicative group, the nonunit bound of Section 6.3 and the last step of (2), both for the Weil height. The paper's main Theorem, bounds (1) and (2), is not formalized: its proof rests on abelian varieties, Néron–Tate heights, higher ramification groups, Sen's theorem, `p`-adic Lie groups, crystalline comparison and Raynaud uniformization, which are not formalized here. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full; no theorem takes a cited result as given, and the Lean files contain no axioms of their own.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 10 distinct declarations across 10 mapped rows (24 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
