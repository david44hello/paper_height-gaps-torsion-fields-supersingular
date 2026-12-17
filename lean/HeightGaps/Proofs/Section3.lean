-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeightGaps.Defs
public import HeightGaps.Proofs.Detection
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Section 3: counting and detection (proofs)

The pair-difference set has at most `|X|^2` elements and avoids zero; the detection step (7)
is `HeightGaps.detect_motion`.
-/

@[expose] public section
noncomputable section
namespace HeightGaps.Proofs

/-- No pair difference vanishes: `‖σ x‖ = ρ < a ρ = ‖a • y‖`. -/
theorem pairDiff_ne_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (σ : V ≃ₗᵢ[ℝ] V) {a ρ : ℝ} (ha : 1 < a) (hρ : 0 < ρ) {X : Set V}
    (hnorm : ∀ x ∈ X, ‖x‖ = ρ) : (0 : V) ∉ pairDiff (⇑σ) a X := by
  rintro ⟨x, hx, y, hy, hxy⟩
  have hσ : ‖σ x‖ = ρ := by rw [LinearIsometryEquiv.norm_map, hnorm x hx]
  have hay : ‖a • y‖ = a * ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hnorm y hy]
  have heq : σ x = a • y := sub_eq_zero.mp hxy
  rw [heq, hay] at hσ
  nlinarith

/-- The pair-difference set of a finite set has at most `|X|^2` elements. -/
theorem pairDiff_ncard_le {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : V → V) (a : ℝ)
    (X : Finset V) : (pairDiff σ a (X : Set V)).ncard ≤ X.card ^ 2 := by
  unfold pairDiff
  rw [← Set.image_prod, sq, ← Set.ncard_coe_finset X, ← Set.ncard_prod]
  exact Set.ncard_image_le ((X.finite_toSet).prod X.finite_toSet)

theorem sec3_2_eq6_proved {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (σ : V ≃ₗᵢ[ℝ] V) (a ρ : ℝ) (ha : 1 < a) (hρ : 0 < ρ) (X : Finset V)
    (hnorm : ∀ x ∈ X, ‖x‖ = ρ) :
    (pairDiff (⇑σ) a (X : Set V)).ncard ≤ X.card ^ 2 ∧ (0 : V) ∉ pairDiff (⇑σ) a (X : Set V) :=
  ⟨pairDiff_ncard_le (⇑σ) a X, pairDiff_ne_zero σ ha hρ (fun x hx => hnorm x hx)⟩

theorem sec3_3_eq7_proved {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (σ t : V ≃ₗᵢ[ℝ] V) (a ρ : ℝ) (ha : 1 < a) (X : Set V) (hX : X.Finite)
    (hnorm : ∀ x ∈ X, ‖x‖ = ρ)
    (hcomm : t '' (σ '' X) = σ '' (t '' X)) (hmove : t '' X ≠ X) :
    ∃ z ∈ t '' pairDiff (⇑σ) a X, z ∉ pairDiff (⇑σ) a X :=
  HeightGaps.detect_motion σ t ha hX hnorm hcomm hmove

end HeightGaps.Proofs
