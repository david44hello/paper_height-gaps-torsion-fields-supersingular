-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.LinearCombination

/-!
# Section 6.2: invertibility of `f(φ)` (proof)

A complex root of `X^h - 1` has absolute value one, so it is not a root of `f`; hence `f` and
`X^h - 1` are coprime over `ℚ`, and a Bézout identity evaluated at `φ` inverts `f(φ)`.
-/

@[expose] public section
noncomputable section
namespace HeightGaps.Proofs

open Polynomial

theorem coprime_X_pow_sub_one (f : ℚ[X]) (hf : ∀ z : ℂ, aeval z f = 0 → 1 < ‖z‖) (h : ℕ)
    (hh : 0 < h) : IsCoprime f (X ^ h - 1) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ f (X ^ h - 1)).mpr ?_
  intro z
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hz : z ^ h = 1 := by
    simpa [sub_eq_zero] using h2
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hh.ne'
  have := hf z h1
  linarith

theorem sec6_2_invertible_proved (f : Polynomial ℚ)
    (hf : ∀ z : ℂ, Polynomial.aeval z f = 0 → 1 < ‖z‖)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : Module.End ℚ V) (h : ℕ) (hh : 0 < h)
    (hφ : φ ^ h = 1) :
    IsUnit (Polynomial.aeval φ f) := by
  obtain ⟨u, v, huv⟩ := coprime_X_pow_sub_one f hf h hh
  have hzero : aeval φ ((X : ℚ[X]) ^ h - 1) = 0 := by
    simp [hφ]
  have hl : aeval φ u * aeval φ f = 1 := by
    have := congrArg (aeval φ) huv
    rw [map_add, map_mul, map_mul, hzero, mul_zero, add_zero, map_one] at this
    exact this
  have hr : aeval φ f * aeval φ u = 1 := by
    have := congrArg (aeval φ) (show f * u + (X ^ h - 1) * v = 1 by linear_combination huv)
    rw [map_add, map_mul, map_mul, hzero, zero_mul, add_zero, map_one] at this
    exact this
  exact ⟨⟨aeval φ f, aeval φ u, hr, hl⟩, rfl⟩

end HeightGaps.Proofs
