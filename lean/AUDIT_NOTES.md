# Audit notes

Notes for readers of [AUDIT.md](AUDIT.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The map's line numbers refer to the paper's Markdown source of version 1.10.

## Status words

- `PROVED`: proved in Lean from the three standard axioms alone, with only the hypotheses stated in the theorem.
- `not formalized`: outside the formalization, for the reason given in the map.

## Rows that need a remark

- `sec3_2_eq6` counts the pair differences of the classes modulo torsion, not of the points: passing to classes can identify distinct points. The bound `|HS| ≤ D^2` on points has its own row, not formalized.
- `sec3_2_eq6` and `sec3_3_eq7` are stated for any real inner product space. The construction of the paper's space (the rational span of the classes of the conjugates of `P`, with a Galois-invariant norm) is not formalized.
- `sec4_3_amplification` takes the recursion `s_{i+1} ≥ min(p s_i, s_i + 1/e)` of (10) as its hypothesis; (10) itself is not formalized. One exponent `j` serves every sequence, as the text's "common `p^j`" requires.
- `sec6_2_invertible` assumes that every complex root of `f` has absolute value greater than one, and that `φ^h = 1` for some `h ≥ 1` (the Galois action on the span factors through a finite group); the paper's `f` has roots of absolute value `√Q` or `Q`, with `Q > 1`.
- `sec7_eq14_multiplicative` uses the disc `|α − 1|_w ≤ |p|_w`, which contains the paper's test disc `|x − 1|_v ≤ |p|_v^2`, and weights places by local degree over `[K : ℚ]`. The paper's probability over the prolongations of a place `v` of the base field `k` equals this weight divided by the fixed factor `[k_v : ℚ_p]/[k : ℚ]`; a probability at least `δ` gives a weight at least `δ [k_v : ℚ_p]/[k : ℚ]`, so the printed (14) for the multiplicative group follows with a constant depending also on `k` and `v`.
- `sec6_3_nonunit` takes the lower bound `|log|α|_w| ≥ (−log|p|_w)/E` at the places of `W` as its hypothesis. In the paper it comes from a nonzero valuation and the ramification index bound `e ≤ C D^2` of Section 6.1, which are not formalized.
- `sec7_4_eq14` takes the determinant inequality of Section 7.4 for every `k ≥ k₀` as its hypothesis, with some number `M ≤ A k^g` of multiples in place of `⌈C_0 k^g⌉`. The inequality itself, for abelian targets, is not formalized.
- `sec8_1_eq1` and `sec8_1_eq2` are the computations that turn the local estimates into the exponents of (1) and (2). The hypotheses of `sec8_1_eq1` are (12) or (13) with (14) at `β = 2`; those of `sec8_1_eq2` are the bound of Section 6.3 for a nonunit, or (12) with (14) at `β = g = 1`. These rest on parts of the paper that are not formalized (apart from (14) for the multiplicative group), so the Theorem is not proved here.
- `sec8_1_eq2_weil` is the last step of (2) stated for Mathlib's Weil height. Its two alternatives are the conclusions of Section 6.3 (nonunit case) and of (12); it does not prove those conclusions. On the route through (12) it applies with `α = P` and `β = R`; in the nonunit case the condition is on the auxiliary point `x ∈ S`, so it applies with `α = x` and `D = D(P)`, and `h(x) ≤ C h(P)` (Section 3.2) passes the bound to `P`. Both alternatives can hold: over `ℚ` at `p`, with `d = C = A = D = 1`, take `α = p` in the first, or `α = β = 1 + p` in the second.

## Route differences

See [WHAT_TO_READ.md](WHAT_TO_READ.md), section "Where Lean takes another route".

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
