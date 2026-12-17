-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeightGaps.Proofs.Determinant
public import HeightGaps.Proofs.Assembly

/-!
# Sections 7.4 and 8.1: from the determinant inequality to (14), and the assembly (proofs)

Specializations of `HeightGaps.determinant_multiples_bound` and
`HeightGaps.polynomial_from_disc`: `(n, s, r) = (2g, 4g + 2, 8)` for (1) and `(1, 2, 2)` for (2).
-/

@[expose] public section
noncomputable section
namespace HeightGaps.Proofs

theorem sec7_4_eq14_proved (β g k₀ : ℕ) (b C A : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ H : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H →
      (∀ k : ℕ, k₀ ≤ k → ∃ M : ℕ, (M : ℝ) ≤ A * (k : ℝ) ^ g ∧
        b * k * δ - C * Real.log (2 * k) ≤ (k : ℝ) * (M : ℝ) ^ β * H) →
      c * δ ^ (β * g + 1) / Real.log (2 / δ) ^ (β * g) ≤ H :=
  HeightGaps.determinant_multiples_bound β g k₀ hb hC hA

theorem sec8_1_eq1_proved (g : ℕ) (hg : 1 ≤ g) (c d A : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ D δ H H' : ℝ, 1 ≤ D → δ ≤ 1 → 0 ≤ H →
      d ≤ δ * D ^ (4 * g + 2) → H' ≤ A * D ^ 8 * H →
      c * δ ^ (2 * g + 1) / Real.log (2 / δ) ^ (2 * g) ≤ H' →
      a ≤ H * D ^ (8 * (g + 1) ^ 2) :=
  HeightGaps.polynomial_from_disc (2 * g) (4 * g + 2) 8 (8 * (g + 1) ^ 2)
    (HeightGaps.abelian_exponent_bound g hg) hc hd hA

theorem sec8_1_eq2_proved (c c₁ d A : ℝ) (hc : 0 < c) (hc₁ : 0 < c₁) (hd : 0 < d)
    (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ D H : ℝ, 1 ≤ D → 0 ≤ H →
      (c₁ ≤ H * D ^ 2 ∨
        ∃ δ H' : ℝ, δ ≤ 1 ∧ d ≤ δ * D ^ 2 ∧ H' ≤ A * D ^ 2 * H ∧
          c * δ ^ 2 / Real.log (2 / δ) ≤ H') →
      a ≤ H * D ^ 8 := by
  obtain ⟨a, ha, hdisc⟩ := HeightGaps.polynomial_from_disc 1 2 2 8 (by norm_num) hc hd hA
  refine ⟨min a c₁, lt_min ha hc₁, ?_⟩
  intro D H hD hH hcase
  rcases hcase with h1 | ⟨δ, H', hδ, hfreq, hcost, hbound⟩
  · have hpow : H * D ^ 2 ≤ H * D ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by norm_num)) hH
    exact (min_le_right _ _).trans (h1.trans hpow)
  · refine (min_le_left _ _).trans (hdisc D δ H H' hD hδ hH hfreq hcost ?_)
    simpa using hbound

end HeightGaps.Proofs
