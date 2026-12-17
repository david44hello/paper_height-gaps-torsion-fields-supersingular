-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic
/-!
# Choice of the Vandermonde size (proof)

The real-variable step behind the Vandermonde height estimate: from the lower bound for every
size `N ≥ 2`, a single choice `N ≈ log(2/δ)/δ` gives `h ≥ c δ^2 / log(2/δ)`.
-/

@[expose] public section
noncomputable section
namespace HeightGaps.Proofs

theorem vandermonde_choice_of_N (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ h : ℝ, 0 < δ → δ ≤ 1 →
      (∀ N : ℕ, 2 ≤ N →
        δ * κ * ((N : ℝ) * ((N : ℝ) - 1) / 2) - (N : ℝ) / 2 * Real.log N ≤
          ((N : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * h) →
      c * δ ^ 2 / Real.log (2 / δ) ≤ h := by
  set A : ℝ := 4 / κ * (1 + 4 / κ) with hA
  have hApos : 0 < A := by positivity
  refine ⟨κ / (2 * (4 + A)), by positivity, ?_⟩
  intro δ h hδ hδ1 hyp
  set L := Real.log (2 / δ) with hL
  have hL2 : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hLhalf : 1 / 2 ≤ L := le_trans (by have := Real.log_two_gt_d9; linarith) hL2
  have hLpos : 0 < L := by linarith
  have hALδ : 0 < A * L / δ := by positivity
  set N : ℕ := ⌈2 + A * L / δ⌉₊ with hN
  have hNge : 2 + A * L / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hNlt : (N : ℝ) < 2 + A * L / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNreal : (2 : ℝ) ≤ N := by linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hNreal
  have hNpos : (0 : ℝ) < N := by linarith
  -- the logarithmic estimate `log N ≤ (δκ/2)(N - 1)`
  have hlog : Real.log N ≤ δ * κ / 2 * ((N : ℝ) - 1) := by
    have hM : Real.log (4 / (δ * κ)) = L + Real.log (2 / κ) := by
      rw [hL, ← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    have hk : Real.log (2 / κ) ≤ 2 / κ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log N = Real.log (4 / (δ * κ)) + Real.log (N * (δ * κ / 4)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hNM : Real.log (N * (δ * κ / 4)) ≤ N * (δ * κ / 4) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hkey1 : (2 + A * L / δ) * (δ * κ / 4) = δ * κ / 2 + L + 4 * L / κ := by
      rw [hA]
      field_simp
      ring
    have hkey2 : (2 + A * L / δ) * (δ * κ / 4) ≤ N * (δ * κ / 4) :=
      mul_le_mul_of_nonneg_right hNge (by positivity)
    have h4L : 2 / κ ≤ 4 * L / κ := by
      gcongr
      linarith
    nlinarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hP : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) / 2 := by positivity
  have hyN := hyp N hN2
  have h1 : (N : ℝ) / 2 * Real.log N ≤ (N : ℝ) / 2 * (δ * κ / 2 * ((N : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have e1 : (N : ℝ) / 2 * (δ * κ / 2 * ((N : ℝ) - 1)) =
      δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by ring
  have e2 : ((N : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * h =
      (((N : ℝ) - 1) * h) * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by ring
  have h2 : δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) ≤
      (((N : ℝ) - 1) * h) * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
    rw [← e2]
    have e3 : δ * κ * ((N : ℝ) * ((N : ℝ) - 1) / 2) =
        δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) +
          δ * κ / 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by ring
    linarith
  have h3 : δ * κ / 2 ≤ ((N : ℝ) - 1) * h := le_of_mul_le_mul_right h2 hP
  have hh : 0 < h := by
    have : 0 < ((N : ℝ) - 1) * h := lt_of_lt_of_le (by positivity) h3
    exact pos_of_mul_pos_right this hN1.le
  have hNub : (N : ℝ) - 1 ≤ (4 + A) * L / δ := by
    have h4 : 4 * L ≤ 4 * L / δ := le_div_self (by positivity) hδ hδ1
    have e4 : (4 + A) * L / δ = 4 * L / δ + A * L / δ := by ring
    rw [e4]
    linarith
  have h4 : δ * κ / 2 ≤ (4 + A) * L / δ * h :=
    le_trans h3 (mul_le_mul_of_nonneg_right hNub hh.le)
  have h5 : δ ^ 2 * κ / 2 ≤ (4 + A) * L * h := by
    have := mul_le_mul_of_nonneg_left h4 hδ.le
    have e5 : δ * ((4 + A) * L / δ * h) = (4 + A) * L * h := by field_simp
    have e6 : δ * (δ * κ / 2) = δ ^ 2 * κ / 2 := by ring
    linarith
  rw [div_le_iff₀ hLpos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end HeightGaps.Proofs
