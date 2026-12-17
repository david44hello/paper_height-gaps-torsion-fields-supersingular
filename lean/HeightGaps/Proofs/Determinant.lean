-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Optimizing the determinant inequality

A single scale works for every disc frequency. The floor choice permits exact estimates
also at frequency one, where the logarithm cannot be replaced by the log of the reciprocal.
-/

open Real

namespace HeightGaps

private theorem half_le_log_ratio {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    1 / 2 ≤ log (2 / δ) := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  exact le_trans (by linarith : 1 / 2 ≤ log 2)
    (log_le_log (by norm_num) ((le_div_iff₀ hδ).2 (by linarith)))

private theorem scale_log_bound {δ R x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hR : 1 ≤ R) (hx : 0 < x) (hscale : x * δ ≤ R ^ 2 * log (2 / δ)) :
    log (2 * x) ≤ 4 * R * log (2 / δ) := by
  have hR0 : 0 < R := by linarith
  have hL := half_le_log_ratio hδ hδ'
  have hq : 0 < 2 / δ := by positivity
  have hmax : x * δ ≤ R ^ 2 * (2 / δ) :=
    hscale.trans (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hq]) (sq_nonneg R))
  have hu : 2 * x ≤ (R * (2 / δ)) ^ 2 := by
    rw [← mul_div_assoc, le_div_iff₀ hδ] at hmax
    field_simp
    nlinarith
  apply (log_le_log (by positivity) hu).trans
  rw [log_pow, log_mul hR0.ne' hq.ne']
  push_cast
  nlinarith [log_le_sub_one_of_pos hR0, mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 hL)]

private theorem determinant_scale {b C R δ : ℝ} {k₀ : ℕ}
    (hb : 0 < b) (hC : 0 ≤ C) (hR : 2 + 2 * (k₀ : ℝ) ≤ R)
    (hcost : 16 * C ≤ b * R) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ k : ℕ, k₀ ≤ k ∧ 0 < (k : ℝ) ∧
      (k : ℝ) * δ ≤ R ^ 2 * log (2 / δ) ∧
      C * log (2 * (k : ℝ)) ≤ b / 2 * (k : ℝ) * δ := by
  set L := log (2 / δ)
  have hL : 1 / 2 ≤ L := half_le_log_ratio hδ hδ'
  have hk₀ : 0 ≤ (k₀ : ℝ) := by positivity
  have hR' : 2 ≤ R := by linarith
  have hmin : 2 + (k₀ : ℝ) ≤ R ^ 2 * L := by
    nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hL)]
  let k := ⌊R ^ 2 * L / δ⌋₊
  have hge : k₀ ≤ k := Nat.le_floor ((le_div_iff₀ hδ).2 (by nlinarith))
  have hlow : R ^ 2 * L < ((k : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  have hhalf : R ^ 2 * L / 2 ≤ (k : ℝ) * δ := by nlinarith
  have hk : 0 < (k : ℝ) := by
    by_contra! h
    nlinarith
  have hup : (k : ℝ) * δ ≤ R ^ 2 * L :=
    (le_div_iff₀ hδ).1 (Nat.floor_le (by positivity))
  refine ⟨k, hge, hk, hup, ?_⟩
  calc
    C * log (2 * (k : ℝ)) ≤ C * (4 * R * L) :=
      mul_le_mul_of_nonneg_left (scale_log_bound hδ hδ' (by linarith) hk hup) hC
    _ = (16 * C) * (R * L / 4) := by ring
    _ ≤ (b * R) * (R * L / 4) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = b / 2 * (R ^ 2 * L / 2) := by ring
    _ ≤ b / 2 * (k : ℝ) * δ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hhalf (by positivity)
    
/-- The determinant estimate with a polynomial multiple bound yields the disc height
inequality. The index `n` is the dimension times the degree of height scaling.
The constant is chosen before the frequency or the height. -/
public theorem determinant_disc_bound (n k₀ : ℕ) {b C A : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ H : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H →
      (∀ k : ℕ, k₀ ≤ k →
        b * k * δ - C * log (2 * k) ≤ A * k * (k : ℝ) ^ n * H) →
      c * δ ^ (n + 1) / log (2 / δ) ^ n ≤ H := by
  let R := 2 + 2 * (k₀ : ℝ) + 16 * C / b
  have hR : 2 + 2 * (k₀ : ℝ) ≤ R := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := by unfold R; positivity
  have hcost : 16 * C ≤ b * R := by
    rw [mul_comm b, ← div_le_iff₀ hb]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨b / 2 / (A * (R ^ 2) ^ n), by positivity, ?_⟩
  intro δ H hδ hδ' hH hdet
  obtain ⟨k, hk₀, hk, hup, hlog⟩ := determinant_scale hb hC hR hcost hδ hδ'
  have hL : 0 < log (2 / δ) := by linarith [half_le_log_ratio hδ hδ']
  have hbasic : b / 2 * δ ≤ A * (k : ℝ) ^ n * H := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hlog, hdet k hk₀]
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    b / 2 * δ ^ (n + 1) = b / 2 * δ * δ ^ n := by rw [pow_succ]; ring
    _ ≤ A * (k : ℝ) ^ n * H * δ ^ n :=
      mul_le_mul_of_nonneg_right hbasic (by positivity)
    _ = A * H * ((k : ℝ) * δ) ^ n := by rw [mul_pow]; ring
    _ ≤ A * H * (R ^ 2 * log (2 / δ)) ^ n := by gcongr
    _ = H * log (2 / δ) ^ n * (A * (R ^ 2) ^ n) := by rw [mul_pow]; ring

/-- Direct form with a separate number of multiples for each degree. -/
public theorem determinant_multiples_bound (β g k₀ : ℕ) {b C A : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ H : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H →
      (∀ k : ℕ, k₀ ≤ k → ∃ M : ℕ, (M : ℝ) ≤ A * (k : ℝ) ^ g ∧
        b * k * δ - C * log (2 * k) ≤ (k : ℝ) * (M : ℝ) ^ β * H) →
      c * δ ^ (β * g + 1) / log (2 / δ) ^ (β * g) ≤ H := by
  obtain ⟨c, hc, h⟩ := determinant_disc_bound (β * g) k₀ hb hC (pow_pos hA β)
  refine ⟨c, hc, ?_⟩
  intro δ H hδ hδ' hH hdet
  apply h δ H hδ hδ' hH
  intro k hk
  obtain ⟨M, hM, hbnd⟩ := hdet k hk
  apply hbnd.trans
  calc
    (k : ℝ) * (M : ℝ) ^ β * H ≤ (k : ℝ) * (A * (k : ℝ) ^ g) ^ β * H := by gcongr
    _ = A ^ β * (k : ℝ) * (k : ℝ) ^ (β * g) * H := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm g β]
      ring

end HeightGaps
