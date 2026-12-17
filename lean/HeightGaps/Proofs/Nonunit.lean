-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Height.NumberField
import HeightGaps.Proofs.Vandermonde
import HeightGaps.Proofs.Section8

/-!
# The nonunit alternative and the relative Weil height bound

At a selected finite place the absolute value of the logarithm accounts
for a positive contribution either from the element or from its inverse.
This gives the nonunit alternative. In the other alternative the auxiliary
element lies in an identity disc at sufficiently many places, so the
Vandermonde bound applies. Both alternatives use normalized heights.
-/

noncomputable section
namespace HeightGaps.Proofs

open NumberField Real Finset

variable {K : Type} [Field K] [NumberField K]

private theorem finite_pos_sum_le_height (α : K) (hα : α ≠ 0) (W : Finset (FinitePlace K)) :
    (∑ w ∈ W, log⁺ (w α)) ≤ Height.logHeight₁ α := by
  classical
  have hs : (Function.mulSupport fun w : FinitePlace K => w α).Finite :=
    FinitePlace.hasFiniteMulSupport hα
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ (s := W ∪ hs.toFinset) ?_]
  · refine le_add_of_nonneg_of_le ?_ ?_
    · exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => posLog_nonneg)
  · intro w hw
    apply mem_union_right
    apply hs.mem_toFinset.mpr
    exact fun he => hw (by simp [he])

private theorem absolute_log_sum_le (α : K) (hα : α ≠ 0) (W : Finset (FinitePlace K)) :
    (∑ w ∈ W, |log (w α)|) ≤ 2 * Height.logHeight₁ α := by
  simp_rw [abs_log_eq_posLog_add_posLog_inv, ← map_inv₀]
  rw [sum_add_distrib, two_mul]
  have hinv := finite_pos_sum_le_height α⁻¹ (inv_ne_zero hα) W
  rw [Height.logHeight₁_inv] at hinv
  exact add_le_add (finite_pos_sum_le_height α hα W) hinv

/-- The total mass is bounded by the height of the reciprocal of the prime.
Writing the prime as a sum of ones bounds this height uniformly in the field. -/
private theorem finite_mass_le_degree_log (p : ℕ) (hp : p.Prime) (W : Finset (FinitePlace K)) :
    (∑ w ∈ W, -log (w (p : K))) ≤ (Module.finrank ℚ K : ℝ) * log p := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    _ ≤ ∑ w ∈ W, log⁺ (w (p : K)⁻¹) := by
      apply sum_le_sum
      intro w _
      rw [map_inv₀, posLog_apply, log_inv]
      exact le_max_right _ _
    _ ≤ Height.logHeight₁ (p : K)⁻¹ :=
      finite_pos_sum_le_height _ (inv_ne_zero hpK) W
    _ = Height.logHeight₁ (p : K) := Height.logHeight₁_inv _
    _ ≤ _ := by
      simpa [NumberField.totalWeight_eq_finrank] using
        Height.logHeight₁_sum_le (range p) (fun _ => (1 : K))

@[expose] public section

/-- The local logarithms at the specified finite places give a lower bound
for the absolute logarithmic Weil height, by inversion symmetry. -/
theorem sec6_3_nonunit_proved (p : ℕ) (hp : p.Prime) {K : Type} [Field K] [NumberField K] (α : K)
    (hα : α ≠ 0) (E : ℝ) (hE : 0 < E) (W : Finset (NumberField.FinitePlace K))
    (hW : ∀ w ∈ W, -Real.log (w (p : K)) / E ≤ |Real.log (w α)|) :
    (∑ w ∈ W, -Real.log (w (p : K))) / (2 * E * (Module.finrank ℚ K : ℝ)) ≤
      Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) := by
  -- Each prime weight is the logarithm of a reciprocal.
  have weight (w : FinitePlace K) : -log (w (p : K)) = log (1 / w (p : K)) := by
    have hpos : 0 < w (p : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [log_div one_ne_zero hpos.ne', log_one, zero_sub]
  have hlocal (w : FinitePlace K) (hw : w ∈ W) :
      log (1 / w (p : K)) ≤ |log (w α)| * E := by
    rw [← weight, ← div_le_iff₀ hE]
    exact hW w hw
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  simp_rw [weight]
  calc
    _ ≤ ∑ w ∈ W, |log (w α)| * E := sum_le_sum hlocal
    _ = (∑ w ∈ W, |log (w α)|) * E := (sum_mul _ _ _).symm
    _ ≤ 2 * Height.logHeight₁ α * E :=
      mul_le_mul_of_nonneg_right (absolute_log_sum_le α hα W) hE.le
    _ = _ := by ring

/-- The two alternatives give the relative exponent eight for Weil height.
The resulting constant is chosen before the number field, element and degree. -/
theorem sec8_1_eq2_weil_proved (p : ℕ) (hp : p.Prime) (d C A : ℝ) (hd : 0 < d) (hC : 0 < C)
    (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ (K : Type) [Field K] [NumberField K] (α : K) (D : ℝ), 1 ≤ D → α ≠ 0 →
      ((∃ W : Finset (NumberField.FinitePlace K),
          (∀ w ∈ W, -Real.log (w (p : K)) / (C * D ^ 2) ≤ |Real.log (w α)|) ∧
          d ≤ (∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p)) ∨
        (∃ (β : K) (W : Finset (NumberField.FinitePlace K)), β ≠ 0 ∧
          (∀ n : ℕ, 0 < n → β ^ n ≠ 1) ∧ (∀ w ∈ W, w (β - 1) ≤ w (p : K)) ∧
          d / D ^ 2 ≤ (∑ w ∈ W, -Real.log (w (p : K))) / ((Module.finrank ℚ K : ℝ) * Real.log p) ∧
          Height.logHeight₁ β ≤ A * D ^ 2 * Height.logHeight₁ α)) →
      a / D ^ 8 ≤ Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) := by
  have hpLog : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨c, hc, hdisc⟩ := sec7_eq14_multiplicative_proved p hp
  obtain ⟨a, ha, hcombine⟩ := sec8_1_eq2_proved c (d * log p / (2 * C)) d A
    hc (by positivity) hd hA
  refine ⟨a, ha, ?_⟩
  intro K _ _ α D hD hα hcase
  have hD0 : 0 < D := by linarith
  have hdeg : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ (by positivity)]
  apply hcombine D _ hD (by positivity)
  rcases hcase with ⟨W, hw, hmass⟩ | ⟨β, W, hβ, hnt, hw, hmass, hcost⟩
  · left
    have hlower := sec6_3_nonunit_proved p hp α hα (C * D ^ 2) (by positivity) W hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlower (sq_nonneg D))
    rw [le_div_iff₀ (by positivity)] at hmass
    field_simp
    linarith only [hmass]
  · right
    have hfreq := (div_le_iff₀ (by positivity)).1 hmass
    have hδ := lt_of_lt_of_le (by positivity) hmass
    refine ⟨_, _, (div_le_one (by positivity)).mpr (finite_mass_le_degree_log p hp W),
      hfreq, ?_, hdisc K β hβ hnt W hw hδ⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcost hdeg.le

end
end HeightGaps.Proofs
end
