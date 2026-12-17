-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# From an identity-disc estimate to the two polynomial bounds

One power of the relative degree for each logarithm suffices for both exponents.
-/

open Real

namespace HeightGaps

private theorem log_frequency_le {D δ d : ℝ} (s : ℕ)
    (hD : 1 ≤ D) (hd : 0 < d) (hfreq : d ≤ δ * D ^ s) :
    log (2 / δ) ≤ (2 / d + (s : ℝ)) * D := by
  have hD0 : 0 < D := by linarith
  have hδ : 0 < δ := pos_of_mul_pos_left (hd.trans_le hfreq) (by positivity)
  have hquot : 2 / δ ≤ 2 / d * D ^ s := by
    rw [div_le_iff₀ hδ, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  apply (log_le_log (by positivity) hquot).trans
  rw [log_mul (by positivity) (by positivity), log_pow, add_mul]
  apply add_le_add
  · exact (log_le_sub_one_of_pos (by positivity : 0 < 2 / d)).trans
      ((sub_le_self _ (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hD))
  · exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hD0]) (by positivity)

/-- Uniform assembly for both targets. The frequency has cost `D ^ s`, the auxiliary
height has cost `D ^ r`, and the disc bound has logarithmic exponent `n`. -/
public theorem polynomial_from_disc (n s r m : ℕ) (hm : s * (n + 1) + n + r ≤ m)
    {c d A : ℝ} (hc : 0 < c) (hd : 0 < d) (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ ∀ D δ H H' : ℝ, 1 ≤ D → δ ≤ 1 → 0 ≤ H →
      d ≤ δ * D ^ s → H' ≤ A * D ^ r * H →
      c * δ ^ (n + 1) / log (2 / δ) ^ n ≤ H' →
      a ≤ H * D ^ m := by
  let L := 2 / d + (s : ℝ)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨c * d ^ (n + 1) / (A * L ^ n), by positivity, ?_⟩
  intro D δ H H' hD hδ' hH hfreq hcost hdisc
  have hD0 : 0 < D := by linarith
  have hδ : 0 < δ := pos_of_mul_pos_left (hd.trans_le hfreq) (by positivity)
  have hlog : 0 < log (2 / δ) := log_pos ((lt_div_iff₀ hδ).2 (by linarith))
  have hbound := (div_le_iff₀ (pow_pos hlog n)).1 (hdisc.trans hcost)
  have hmax : log (2 / δ) ≤ L * D := log_frequency_le s hD hd hfreq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hm) hH)
  apply (div_le_iff₀ (by positivity)).2
  calc
    c * d ^ (n + 1) ≤ c * (δ * D ^ s) ^ (n + 1) := by gcongr
    _ = c * δ ^ (n + 1) * (D ^ s) ^ (n + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ (A * D ^ r * H * log (2 / δ) ^ n) * (D ^ s) ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ (A * D ^ r * H * (L * D) ^ n) * (D ^ s) ^ (n + 1) := by gcongr
    _ = H * D ^ (s * (n + 1) + n + r) * (A * L ^ n) := by
      rw [pow_add D _ r, pow_add D _ n, pow_mul D, mul_pow]
      ring

/-- The spare exponent absorbs all `2g` logarithms, even in dimension one. -/
public theorem abelian_exponent_bound (g : ℕ) (hg : 1 ≤ g) :
    (4 * g + 2) * (2 * g + 1) + 2 * g + 8 ≤ 8 * (g + 1) ^ 2 := by
  nlinarith

end HeightGaps
