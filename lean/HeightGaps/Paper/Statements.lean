-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeightGaps.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import HeightGaps.Proofs.Section3
public import HeightGaps.Proofs.Amplification
public import HeightGaps.Proofs.Invertible
public import HeightGaps.Proofs.Vandermonde
public import HeightGaps.Proofs.Section8
public import HeightGaps.Proofs.Nonunit

/-!
# Statements of the paper

One theorem per formalized claim, named by the paper's section and equation numbers.

The Theorem itself, bounds (1) and (2), is not formalized: it rests on abelian varieties,
Néron–Tate heights, upper-numbering ramification groups, Sen's theorem, `p`-adic Lie groups,
crystalline comparison and Raynaud uniformization. What is
formalized are the paper's own self-contained steps: the counting and detection steps (6) and
(7) of Section 3, read in a real inner product space; the amplification count of Section 4.3;
the invertibility of `f(φ)` in Section 6.2; estimate (14) for the multiplicative group, for the
absolute logarithmic Weil height; the passage from the determinant inequality of Section 7.4 to
(14); the exponent assembly of Section 8.1 that turns the local estimates into (1) and (2); and,
for the multiplicative group, the nonunit bound of Section 6.3 and the last step of (2), both for
the absolute logarithmic Weil height.
-/

@[expose] public section

noncomputable section

namespace HeightGaps

/-! ## Section 3: removing torsion translations -/

/-- Section 3.2, (6) and the line before it. In a real inner product space (the rational span of
the classes modulo torsion, with a Galois-invariant norm), let `X` (the classes of `O`) be a
finite set of vectors of the same norm `ρ > 0`, let `σ` be a linear isometry and `a > 1`. Then the
set of all pair differences `σ x - a y` has at most `|X|^2` elements, and none of them is zero
(every element of `S` has infinite order). -/
theorem sec3_2_eq6 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (σ : V ≃ₗᵢ[ℝ] V) (a ρ : ℝ) (ha : 1 < a) (hρ : 0 < ρ) (X : Finset V)
    (hnorm : ∀ x ∈ X, ‖x‖ = ρ) :
    (pairDiff (⇑σ) a (X : Set V)).ncard ≤ X.card ^ 2 ∧ (0 : V) ∉ pairDiff (⇑σ) a (X : Set V) :=
  HeightGaps.Proofs.sec3_2_eq6_proved σ a ρ ha hρ X hnorm

/-- Section 3.3, (7). In a real inner product space, let `X` (the classes `π(O)`) be a finite set
of vectors of one common norm, let `σ` and `t` be linear isometries with `t(σ X) = σ(t X)` (as
`[t, σ]` lies in `H^+`, which stabilizes `π(O)`), and let `a > 1`. If `t` moves `X`, then `t`
moves the set `π(S)` of all pair differences `σ x - a y`: some element of `t π(S)` lies outside
`π(S)` (the sentence after (7): there is `x ∈ tS` with `π(x) ∉ π(S)`). -/
theorem sec3_3_eq7 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (σ t : V ≃ₗᵢ[ℝ] V) (a ρ : ℝ) (ha : 1 < a) (X : Set V) (hX : X.Finite)
    (hnorm : ∀ x ∈ X, ‖x‖ = ρ)
    (hcomm : t '' (σ '' X) = σ '' (t '' X)) (hmove : t '' X ≠ X) :
    ∃ z ∈ t '' pairDiff (⇑σ) a X, z ∉ pairDiff (⇑σ) a X :=
  HeightGaps.Proofs.sec3_3_eq7_proved σ t a ρ ha X hX hnorm hcomm hmove

/-! ## Section 4.3: amplification into a fixed disc -/

/-- Section 4.3, the consequence of (10). Let `p` be prime, `e ≥ 1`, `c > 0` and let `s₁ > 0` be
the depth of the fixed disc. There is `C > 0` such that for every `D ≥ 1` one common exponent `j`
with `p^j ≤ C D^2` works for every sequence of depths `s_i` (of `[p^i]` times a lift difference)
with `s_0 ≥ c D^{-2}` and `s_{i+1} ≥ min(p s_i, s_i + 1/e)`: then `s_j ≥ s₁`. -/
theorem sec4_3_amplification (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (c s₁ : ℝ) (hc : 0 < c)
    (hs₁ : 0 < s₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∃ j : ℕ, (p : ℝ) ^ j ≤ C * (D : ℝ) ^ 2 ∧
      ∀ s : ℕ → ℝ, c / (D : ℝ) ^ 2 ≤ s 0 →
        (∀ i, min ((p : ℝ) * s i) (s i + 1 / (e : ℝ)) ≤ s (i + 1)) → s₁ ≤ s j :=
  HeightGaps.Proofs.sec4_3_amplification_proved p e hp he c s₁ hc hs₁

/-! ## Section 6.2: Frobenius on the semiabelian fibre -/

/-- Section 6.2, invertibility of `f(φ_w)` on the orbit span. Let `f` be a rational polynomial
all of whose complex roots have absolute value greater than one (for the paper's `f` they are
`√Q` or `Q`, with `Q > 1`), and let `φ` be a linear map of a rational vector space with `φ^h = 1`
for some `h ≥ 1` (the Galois action on the span factors through a finite group). Then `f(φ)` is
invertible. -/
theorem sec6_2_invertible (f : Polynomial ℚ)
    (hf : ∀ z : ℂ, Polynomial.aeval z f = 0 → 1 < ‖z‖)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : Module.End ℚ V) (h : ℕ) (hh : 0 < h)
    (hφ : φ ^ h = 1) :
    IsUnit (Polynomial.aeval φ f) :=
  HeightGaps.Proofs.sec6_2_invertible_proved f hf φ h hh hφ

/-! ## Section 6.3: the multiplicative target -/

/-- Section 6.3, the first alternative: summing local contributions to `h(x) + h(1/x)`. Let
`α ≠ 0` in a number field `K`, `p` prime, `E > 0`, and let `W` be a finite set of finite places at
which `|log |α|_w| ≥ (-log |p|_w) / E` (a nonzero valuation, with ramification index at most `E`;
the paper takes `E = C D^2`). Then the absolute logarithmic Weil height satisfies
`h(α) ≥ (Σ_{w ∈ W} -log |p|_w) / (2 E [K : ℚ])`. -/
theorem sec6_3_nonunit (p : ℕ) (hp : p.Prime) {K : Type} [Field K] [NumberField K] (α : K)
    (hα : α ≠ 0) (E : ℝ) (hE : 0 < E) (W : Finset (NumberField.FinitePlace K))
    (hW : ∀ w ∈ W, -Real.log (w (p : K)) / E ≤ |Real.log (w α)|) :
    (∑ w ∈ W, -Real.log (w (p : K))) / (2 * E * (Module.finrank ℚ K : ℝ)) ≤
      Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) :=
  HeightGaps.Proofs.sec6_3_nonunit_proved p hp α hα E hE W hW

/-! ## Section 7: a height estimate from an identity disc -/

/-- Section 7.1, (14) for the multiplicative group (`β = g = 1`), for the absolute logarithmic
Weil height `h(α) = logHeight₁ α / [K : ℚ]`. Let `α ≠ 0` in a number field `K`, not a root of
unity, and let `W` be a finite set of finite places `w` of `K` at which `|α - 1|_w ≤ |p|_w`. (The
paper's test disc `|z|_v ≤ p^{-1}` in the coordinate `z = (x - 1)/p` lies inside this one.) Let
`δ` be the weight of `W`: the sum over `w ∈ W` of `-log |p|_w`, divided by `[K : ℚ] log p`. If
`δ > 0` then `h(α) ≥ c δ^2 / log(2/δ)`, with `c > 0` depending only on `p`. -/
theorem sec7_eq14_multiplicative (p : ℕ) (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (α : K), α ≠ 0 →
      (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
      ∀ W : Finset (NumberField.FinitePlace K), (∀ w ∈ W, w (α - 1) ≤ w (p : K)) →
      0 < (∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p) →
      c * ((∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p)) ^ 2 /
          Real.log (2 / ((∑ w ∈ W, -Real.log (w (p : K))) /
            ((Module.finrank ℚ K : ℝ) * Real.log p))) ≤
        Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) :=
  HeightGaps.Proofs.sec7_eq14_multiplicative_proved p hp

/-- Section 7.4, the last step: from the determinant inequality to (14). Let `β, g ≥ 0`,
`b > 0`, `C ≥ 0`, `A > 0`. There is `c > 0` such that for every disc frequency `0 < δ ≤ 1` and
every height `H = h_B(R) ≥ 0`: if for every `k ≥ k₀` some number `M ≤ A k^g` of multiples
satisfies `k M^β H ≥ b k δ - C log(2k)`, then `H ≥ c δ^{βg+1} / log(2/δ)^{βg}`. -/
theorem sec7_4_eq14 (β g k₀ : ℕ) (b C A : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ H : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H →
      (∀ k : ℕ, k₀ ≤ k → ∃ M : ℕ, (M : ℝ) ≤ A * (k : ℝ) ^ g ∧
        b * k * δ - C * Real.log (2 * k) ≤ (k : ℝ) * (M : ℝ) ^ β * H) →
      c * δ ^ (β * g + 1) / Real.log (2 / δ) ^ (β * g) ≤ H :=
  HeightGaps.Proofs.sec7_4_eq14_proved β g k₀ b C A hb hC hA

/-! ## Section 8.1: assembly -/

/-- Section 8.1, the exponent of (1). Let `g ≥ 1` and `c, d, A > 0`. There is `a > 0` such
that: if `H = h_B(P) ≥ 0`, `D ≥ 1`, the point `R` lies in the disc with frequency `δ ≤ 1`,
`δ ≥ d D^{-(4g+2)}`, its height `H' = h_B(R)` satisfies `H' ≤ A D^8 H`, and (14) with `β = 2`
gives `H' ≥ c δ^{2g+1} / log(2/δ)^{2g}`, then `H ≥ a D^{-8(g+1)^2}`. -/
theorem sec8_1_eq1 (g : ℕ) (hg : 1 ≤ g) (c d A : ℝ) (hc : 0 < c) (hd : 0 < d) (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ D δ H H' : ℝ, 1 ≤ D → δ ≤ 1 → 0 ≤ H →
      d ≤ δ * D ^ (4 * g + 2) → H' ≤ A * D ^ 8 * H →
      c * δ ^ (2 * g + 1) / Real.log (2 / δ) ^ (2 * g) ≤ H' →
      a ≤ H * D ^ (8 * (g + 1) ^ 2) :=
  HeightGaps.Proofs.sec8_1_eq1_proved g hg c d A hc hd hA

/-- Section 8.1, the exponent of (2). Let `c, c₁, d, A > 0`. There is `a > 0` such that for every
`D ≥ 1` and Weil height `H = h(P) ≥ 0`: if either `H ≥ c₁ D^{-2}` (the nonunit case of Section
6.3), or there is a point `R` of height `H' ≤ A D^2 H` lying in the disc with frequency `δ ≤ 1`,
`δ ≥ d D^{-2}`, and `H' ≥ c δ^2 / log(2/δ)` by (14) with `β = g = 1`, then `H ≥ a D^{-8}`. -/
theorem sec8_1_eq2 (c c₁ d A : ℝ) (hc : 0 < c) (hc₁ : 0 < c₁) (hd : 0 < d) (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ D H : ℝ, 1 ≤ D → 0 ≤ H →
      (c₁ ≤ H * D ^ 2 ∨
        ∃ δ H' : ℝ, δ ≤ 1 ∧ d ≤ δ * D ^ 2 ∧ H' ≤ A * D ^ 2 * H ∧
          c * δ ^ 2 / Real.log (2 / δ) ≤ H') →
      a ≤ H * D ^ 8 :=
  HeightGaps.Proofs.sec8_1_eq2_proved c c₁ d A hc hc₁ hd hA

/-- Section 8.1, (2) for the absolute logarithmic Weil height, from the two alternatives of
Sections 6.3 and 5.3. Let `p` be prime and `d, C, A > 0`. There is `a > 0` such that for every
number field `K`, every `α ≠ 0` in `K` and every `D ≥ 1`: if either `α` has
`|log |α|_w| ≥ (-log |p|_w) / (C D^2)` on a set `W` of finite places of weight at least `d` (the
nonunit case), or some `β ∈ K`, nonzero and not a root of unity, satisfies `|β - 1|_w ≤ |p|_w` on a
set `W` of weight at least `d D^{-2}` and `h(β) ≤ A D^2 h(α)` (the conclusion of (12)), then
`h(α) ≥ a D^{-8}`. The weight of `W` is `Σ_{w ∈ W} -log |p|_w / ([K : ℚ] log p)`. -/
theorem sec8_1_eq2_weil (p : ℕ) (hp : p.Prime) (d C A : ℝ) (hd : 0 < d) (hC : 0 < C)
    (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ (K : Type) [Field K] [NumberField K] (α : K) (D : ℝ), 1 ≤ D → α ≠ 0 →
      ((∃ W : Finset (NumberField.FinitePlace K),
          (∀ w ∈ W, -Real.log (w (p : K)) / (C * D ^ 2) ≤ |Real.log (w α)|) ∧
          d ≤ (∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p)) ∨
        (∃ (β : K) (W : Finset (NumberField.FinitePlace K)), β ≠ 0 ∧
          (∀ n : ℕ, 0 < n → β ^ n ≠ 1) ∧ (∀ w ∈ W, w (β - 1) ≤ w (p : K)) ∧
          d / D ^ 2 ≤ (∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p) ∧
          Height.logHeight₁ β ≤ A * D ^ 2 * Height.logHeight₁ α)) →
      a / D ^ 8 ≤ Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) :=
  HeightGaps.Proofs.sec8_1_eq2_weil_proved p hp d C A hd hC hA

end HeightGaps
