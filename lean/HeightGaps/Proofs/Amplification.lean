-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4.3: amplification into a fixed disc (proof)

We first obtain the lower bound min(p^i s₀, 1/e). Once the depth reaches 1/e,
each further step adds at least 1/e, since p ≥ 2. The first crossing depends
only on the initial lower bound and the remaining number of steps is fixed.
-/

noncomputable section
namespace HeightGaps.Proofs

private theorem first_crossing {p y : ℝ} (hp : 1 < p) :
    ∃ i : ℕ, y ≤ p ^ i ∧ p ^ i ≤ max 1 (p * y) := by
  classical
  have hex : ∃ i : ℕ, y ≤ p ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt y hp
    exact ⟨i, hi.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize he : Nat.find hex = k
  cases k with
  | zero => simp
  | succ j =>
    have hj : j < Nat.find hex := by rw [he]; exact Nat.lt_succ_self j
    have hj' : p ^ j < y := lt_of_not_ge (Nat.find_min hex hj)
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left hj'.le (by linarith)) (le_max_right _ _)

private theorem depth_geometric {p b u : ℝ} (hp : 2 ≤ p) (hb : 0 < b)
    (s : ℕ → ℝ) (hstart : u ≤ s 0) (hu : 0 ≤ u)
    (hstep : ∀ i, min (p * s i) (s i + b) ≤ s (i + 1)) (i : ℕ) :
    min (p ^ i * u) b ≤ s i := by
  induction i with
  | zero => simpa using (min_le_left u b).trans hstart
  | succ i ih =>
    have hp0 : 0 ≤ p := by linarith
    have hs : 0 ≤ s i := (le_min (by positivity) hb.le).trans ih
    apply le_trans _ (hstep i)
    apply le_min
    · rw [pow_succ', mul_assoc]
      rcases le_total (p ^ i * u) b with h | h
      · rw [min_eq_left h] at ih
        exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ih hp0)
      · rw [min_eq_right h] at ih
        exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by linarith)

private theorem depth_linear {p b : ℝ} (hp : 2 ≤ p) (hb : 0 < b)
    (s : ℕ → ℝ) (hstep : ∀ i, min (p * s i) (s i + b) ≤ s (i + 1))
    {i : ℕ} (hi : b ≤ s i) (N : ℕ) : ((N : ℝ) + 1) * b ≤ s (i + N) := by
  induction N with
  | zero => simpa using hi
  | succ N ih =>
    rw [← Nat.add_assoc]
    apply le_trans _ (hstep (i + N))
    have hn : 0 ≤ (N : ℝ) := by positivity
    have hs : b ≤ s (i + N) := by nlinarith
    push_cast
    apply le_min <;> nlinarith

/-- A common power, bounded by a constant times the degree squared,
amplifies every depth sequence satisfying the multiplication estimate (10).
Take `b = 1 / e` and `T` the fixed depth of the test disc. -/
private theorem amplify_depth {p b c : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D → ∃ j : ℕ, p ^ j ≤ C * D ^ 2 ∧
      ∀ s : ℕ → ℝ, c / D ^ 2 ≤ s 0 →
        (∀ i, min (p * s i) (s i + b) ≤ s (i + 1)) → T ≤ s j := by
  have hp0 : 0 < p := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (T / b)
  have hNT := (div_lt_iff₀ hb).mp hN
  refine ⟨max 1 (p * b / c) * p ^ N, by positivity, ?_⟩
  intro D hD
  have hD0 : 0 < D := by linarith
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  obtain ⟨i, hi, hupper⟩ := first_crossing (y := b * D ^ 2 / c) (by linarith : 1 < p)
  refine ⟨i + N, ?_, ?_⟩
  · rw [pow_add, mul_right_comm _ (p ^ N)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply hupper.trans
    rw [max_mul_of_nonneg _ _ (sq_nonneg D), one_mul]
    exact max_le_max hD2 (by rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc])
  · intro s hs hstep
    have hcross : b ≤ p ^ i * (c / D ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact (div_le_iff₀ hc).1 hi
    have hi' := depth_geometric hp hb s hs (by positivity) hstep i
    rw [min_eq_right hcross] at hi'
    exact le_trans (by linarith) (depth_linear hp hb s hstep hi' N)

@[expose] public section

theorem sec4_3_amplification_proved (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (c s₁ : ℝ)
    (hc : 0 < c) (hs₁ : 0 < s₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∃ j : ℕ, (p : ℝ) ^ j ≤ C * (D : ℝ) ^ 2 ∧
      ∀ s : ℕ → ℝ, c / (D : ℝ) ^ 2 ≤ s 0 →
        (∀ i, min ((p : ℝ) * s i) (s i + 1 / (e : ℝ)) ≤ s (i + 1)) → s₁ ≤ s j := by
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have he' : 0 < (e : ℝ) := by exact_mod_cast (show 0 < e from he)
  -- A depth increment larger than the target depth is unnecessary.
  let b := min (1 / (e : ℝ)) s₁
  have hb : 0 < b := lt_min (by positivity) hs₁
  obtain ⟨C, hC, h⟩ := amplify_depth hp' hb hc s₁
  refine ⟨C, hC, ?_⟩
  intro D hD
  obtain ⟨j, hj, hj'⟩ := h D (by exact_mod_cast hD)
  refine ⟨j, hj, ?_⟩
  intro s hs hstep
  apply hj' s hs
  intro i
  exact (min_le_min le_rfl (add_le_add le_rfl (min_le_left _ _))).trans (hstep i)

end
end HeightGaps.Proofs
