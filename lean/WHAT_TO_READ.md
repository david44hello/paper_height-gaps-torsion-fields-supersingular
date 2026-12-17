# What to read

This folder proves in Lean 4 selected self-contained steps of the paper's proofs that Lean's mathematical library (Mathlib) can state. The paper's main Theorem, bounds (1) and (2), is not formalized.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or the reason a claim is outside the formalization. The statements are in [HeightGaps/Paper/Statements.lean](HeightGaps/Paper/Statements.lean), and the shared definition is in [HeightGaps/Defs.lean](HeightGaps/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`. The Lean files contain no axioms of their own, and no theorem takes a cited result as a hypothesis.

## The definition and the heights

- `pairDiff σ a X`: the set of all pair differences `σ x − a • y` with `x, y ∈ X`. This is the set `S = σ O − [a] O` of Section 3.2, read on classes modulo torsion.
- Heights are Mathlib's: `Height.logHeight₁ α` on a number field `K` is the sum over all places of `log⁺|α|_v`, the archimedean places counted with their multiplicities, and `logHeight₁ α / [K : ℚ]` is the absolute logarithmic Weil height `h(α)`. The finite places are Mathlib's `NumberField.FinitePlace K`, normalized so that the product formula holds.

## Proved

Section 3, removing torsion translations. The paper works in the real vector space spanned by the classes modulo torsion of the conjugates of `P`, with a Galois-invariant Euclidean norm. The theorems are stated for any real inner product space, a finite set `X` of vectors of one common norm `ρ` (the classes of the orbit `O`), linear isometries `σ` and `t`, and `a > 1`:
- (6), read on classes, with `ρ > 0`: the pair-difference set has at most `|X|^2` elements, and none of them is zero, so every element of `S` has infinite order.
- (7) and the sentence after it: if `t(σ X) = σ(t X)` and `t` moves `X`, then some element of `t(pairDiff σ a X)` lies outside `pairDiff σ a X`.

Section 4.3, amplification: let `p` be prime, `e ≥ 1`, `c > 0` and `s₁ > 0`. There is `C > 0` such that for every `D ≥ 1` one exponent `j` with `p^j ≤ C D^2` works for every sequence of depths with `s_0 ≥ c D^{−2}` and `s_{i+1} ≥ min(p s_i, s_i + 1/e)`: then `s_j ≥ s₁`. The recursion is the estimate (10); the theorem takes it as its hypothesis.

Section 6.2: if every complex root of a rational polynomial `f` has absolute value greater than one, and `φ` is a linear map of a rational vector space with `φ^h = 1` for some `h ≥ 1`, then `f(φ)` is invertible.

Section 6.3, the multiplicative target, for the absolute logarithmic Weil height: let `p` be prime, `α ≠ 0` in a number field `K`, `E > 0`, and let `W` be a finite set of finite places with `|log|α|_w| ≥ (−log|p|_w)/E` at each `w ∈ W` (a nonzero valuation with ramification index at most `E`; the paper takes `E = C D^2`). Then `h(α) ≥ (Σ_{w ∈ W} −log|p|_w) / (2 E [K : ℚ])`. The proof sums `log⁺|α|_w + log⁺|α^{−1}|_w = |log|α|_w|` over `W` and uses `h(α^{−1}) = h(α)`.

Section 7, the estimate (14):
- For the multiplicative group (`β = g = 1`), with no further hypothesis: let `p` be prime, let `α ≠ 0` in a number field `K` not be a root of unity, and let `W` be a finite set of finite places `w` of `K` with `|α − 1|_w ≤ |p|_w`. Put `δ_W = Σ_{w ∈ W} (−log|p|_w) / ([K : ℚ] log p)`. If `δ_W > 0` then `h(α) ≥ c δ_W^2 / log(2/δ_W)`, with `c > 0` depending only on `p`.
- The last step of Section 7.4: let `β, g ≥ 0`, `b > 0`, `C ≥ 0`, `A > 0`, and fix `k₀`. If for every `k ≥ k₀` some number `M ≤ A k^g` of multiples satisfies `k M^β H ≥ b k δ − C log(2k)`, with `0 < δ ≤ 1` and `H ≥ 0`, then `H ≥ c δ^{βg+1} / log(2/δ)^{βg}`, with `c > 0` independent of `δ` and `H`.

How the first item gives the paper's (14) for the multiplicative group. The paper's test disc is `|z|_v ≤ p^{−1}` in the coordinate `z = (x − 1)/p`, that is `|x − 1|_v ≤ |p|_v^2`. It lies inside the disc `|x − 1|_w ≤ |p|_w` of the theorem. The paper's `δ` is a probability over the prolongations of one place `v` of the base field `k` above `p`. The theorem's `δ_W` weights each place by its local degree over `[K : ℚ]`. For `W` the prolongations of `v` at which the point lies in the paper's disc, `δ_W` is the actual probability of the disc times the fixed factor `[k_v : ℚ_p]/[k : ℚ]`, so it is at least `δ [k_v : ℚ_p]/[k : ℚ]` when that probability is at least `δ`. So the printed bound follows, with a constant that also depends on `k` and `v`.

Section 8.1, the exponents of (1) and (2):
- (1): let `g ≥ 1` and `c, d, A > 0`. There is `a > 0` such that if `D ≥ 1`, `H ≥ 0`, the frequency satisfies `d D^{−(4g+2)} ≤ δ ≤ 1`, `H' ≤ A D^8 H` and `H' ≥ c δ^{2g+1} / log(2/δ)^{2g}`, then `H ≥ a D^{−8(g+1)^2}`.
- (2): let `c, c₁, d, A > 0`. There is `a > 0` such that if `D ≥ 1`, `H ≥ 0`, and either `H ≥ c₁ D^{−2}` (the case of Section 6.3 where the point is not a unit at many places), or some `H'` and `δ` satisfy `d D^{−2} ≤ δ ≤ 1`, `H' ≤ A D^2 H` and `H' ≥ c δ^2 / log(2/δ)`, then `H ≥ a D^{−8}`.
- (2) for the absolute logarithmic Weil height: let `p` be prime and `d, C, A > 0`. There is `a > 0` such that for every number field `K`, every `α ≠ 0` in `K` and every `D ≥ 1`: if either `|log|α|_w| ≥ (−log|p|_w)/(C D^2)` on a set `W` of finite places of weight at least `d`, or some `β ∈ K`, nonzero and not a root of unity, satisfies `|β − 1|_w ≤ |p|_w` on a set `W` of weight at least `d D^{−2}` and `h(β) ≤ A D^2 h(α)`, then `h(α) ≥ a D^{−8}`. Here the weight of `W` is `Σ_{w ∈ W} (−log|p|_w) / ([K : ℚ] log p)`. It combines the two previous theorems of Sections 6.3 and 7 with the exponent of (2). How it applies in the paper: on the route through (12), take `α = P` and `β = R`. In the nonunit case of Section 6.3 the condition holds for the auxiliary point `x ∈ S`, not necessarily for `P`; take `α = x` with `D = D(P)`, and pass to `P` by `h(x) ≤ C h(P)` (Section 3.2), which changes only the constant.

These are implications. The hypotheses of the first are (12) or (13) with (14) at `β = 2`; those of the second are the bound of Section 6.3 for a point that is not a unit at many places, or (12) with (14) at `β = g = 1`. The third needs only the two alternatives themselves: the nonunit places with the ramification bound, or the point `β` given by (12). These inputs rest on parts of the paper that are not formalized, so bounds (1) and (2) themselves are not proved here.

## Not formalized

The Theorem, bounds (1) and (2), and the parts of the proof that rest on abelian varieties over number fields and their Néron–Tate heights: the Frobenius lift condition of Section 1.1 and the reductions of Section 1.2, the normal closures of inertia and the Frobenius quotient of Section 2 (higher ramification groups, Sen's theorem, `p`-adic Lie groups, crystalline comparison), the Galois steps of Sections 3.1 and 3.2, the local coordinates of Section 4 (Raynaud uniformization and formal groups), the deep case of Section 5, the shallow case of Section 6 apart from the invertibility of `f(φ)` and the nonunit bound of Section 6.3 (the ramification bound it uses is not formalized), the estimate (14) for abelian targets with Sections 7.2 to 7.4 up to the determinant inequality, and the consequences of Section 8.2. Each has its own row and reason in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Where Lean takes another route

- Section 3.3, (7): the text compares convex hulls, uses support functions and Minkowski sums, and then exposed points. The Lean proof works directly with the maxima of linear functionals over the finite sets. If the two pair-difference sets agree, the difference of these maxima is multiplied by `a` at each step and stays bounded, so it vanishes; the Cauchy–Schwarz inequality for vectors of one norm then gives equality of the sets. It uses no convex hulls and needs only `t(σ X) = σ(t X)` as sets.
- Section 3.2: that no pair difference is zero is shown by comparing norms, `‖σ x‖ = ρ < a ρ = ‖a y‖`, in place of the text's comparison of heights.
- Section 7, (14) for the multiplicative group: the text evaluates a basis of sections of `O(k)` on the projective line at multiples of the point and bounds the determinant. The Lean proof uses the Vandermonde determinant of the powers of `α`, which is that determinant for the basis of monomials. At the archimedean places it expands the determinant over permutations and bounds every entry by the largest power of `α`. This changes only the constant.
- Section 8.1: the text bounds `log(2/δ)` by a multiple of `log(2D)` and absorbs the logarithms into the spare exponent `8g − 2`. The Lean proof bounds `log(2/δ)` by a multiple of `D` and spends one power of `D` on each of the `2g` logarithms, which the same spare exponent covers (`6g ≥ 2`). For (2) it spends one power on the single logarithm and reaches `D^{−8}` directly.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `HeightGaps/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build of the project: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 10 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md). [PrintAxioms.lean](PrintAxioms.lean) repeats all ten.
- The Lean kernel replayed the 12 modules containing declarations. The root module contains imports only.
- The export of the library's 70 declarations, which include the 10 theorems, with all their dependencies (59,744 export records) was checked by Lean's kernel checkers `leanchecker` and `leanchecker-paranoid` (export mode), by Lean4Lean, by con-leche and con-ron, and by NanoDa (two runs, the second with NanoDa 0.4.32). All seven checker runs passed.
- `lake comparator` in standard mode and in `--paranoid` mode, each with NanoDa 0.4.32 as described in [comparator/README.md](../comparator/README.md): both runs accepted the 10 statements, ending with `Your solution is okay!`. The `--paranoid` mode also runs the kernels bundled with the comparator.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
