-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Detecting motion after translation cancellation

For two finite subsets of one sphere, equality of the pair-difference sets
forces equality of the original sets. A separating direction for one set
would give a separating direction for the other with a strictly larger gap.
Iteration contradicts Cauchy–Schwarz. No choice of a compatible ordering of
the two orbits is needed.
-/

open scoped RealInnerProductSpace

namespace HeightGaps

variable {E : Type*}

private theorem max_on_set {X : Set E} (hX : X.Finite) (hx : X.Nonempty) (f : E → ℝ) :
    ∃ z ∈ X, ∀ y ∈ X, f y ≤ f z := by
  classical
  obtain ⟨z,hz,hm⟩ := hX.toFinset.exists_max_image f (by simpa using hx)
  exact ⟨z, hX.mem_toFinset.mp hz, fun y hy => hm y (hX.mem_toFinset.mpr hy)⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gap_bound {X Y : Set E} (σ : E ≃ₗᵢ[ℝ] E) {a r d : ℝ} (ha : 1 < a)
    (hX : X.Finite) (hY : Y.Finite) (hy : Y.Nonempty)
    (hrX : ∀ z ∈ X, ‖z‖ = r) (hrY : ∀ z ∈ Y, ‖z‖ = r)
    (he : Set.image2 (fun u v => σ u - a • v) X X =
          Set.image2 (fun u v => σ u - a • v) Y Y)
    {x u : E} (hx : x ∈ X) (hgap : ∀ y ∈ Y, d ≤ ⟪u, x⟫ - ⟪u, y⟫)
    (n : ℕ) : a ^ n * d ≤ 2 * ‖u‖ * r := by
  induction n generalizing X Y x u d with
  | zero =>
    obtain ⟨y, hy⟩ := hy
    have hp := real_inner_le_norm u x
    have hm := (abs_le.mp (abs_real_inner_le_norm u y)).1
    rw [hrX x hx] at hp
    rw [hrY y hy] at hm
    rw [pow_zero]
    linarith [hgap y hy]
  | succ n ih =>
    obtain ⟨z, hz, hmin⟩ := max_on_set hX ⟨x, hx⟩ (fun w => -⟪u, σ w⟫)
    have hmem : σ z - a • x ∈ Set.image2 (fun u v => σ u - a • v) Y Y :=
      he ▸ Set.mem_image2.mpr ⟨z, hz, x, hx, rfl⟩
    obtain ⟨w, hw, y, hy', hwy⟩ := Set.mem_image2.mp hmem
    have hd : ∀ z' ∈ X, a * d ≤ ⟪-σ.symm u, w⟫ - ⟪-σ.symm u, z'⟫ := by
      intro z' hz'
      have heq := congrArg (fun v => ⟪u, v⟫) hwy
      simp only [inner_sub_right, real_inner_smul_right] at heq
      have hinner (v : E) : ⟪σ.symm u, v⟫ = ⟪u, σ v⟫ := by
        simpa using (σ.inner_map_map (σ.symm u) v).symm
      rw [inner_neg_left, inner_neg_left, hinner, hinner]
      linarith only [heq, hmin z' hz', mul_le_mul_of_nonneg_left (hgap y hy') (by linarith : 0 ≤ a)]
    rw [pow_succ, mul_assoc]
    simpa only [norm_neg, σ.symm.norm_map] using
      ih hY hX ⟨x, hx⟩ hrY hrX he.symm hw hd

private theorem subset_of_pair_eq {X Y : Set E} (σ : E ≃ₗᵢ[ℝ] E) {a r : ℝ} (ha : 1 < a)
    (hX : X.Finite) (hY : Y.Finite) (hrX : ∀ z ∈ X, ‖z‖ = r)
    (hrY : ∀ z ∈ Y, ‖z‖ = r)
    (he : Set.image2 (fun u v => σ u - a • v) X X =
          Set.image2 (fun u v => σ u - a • v) Y Y) :
    X ⊆ Y := by
  intro x hx
  by_contra hn
  have ht : σ x - a • x ∈ Set.image2 (fun u v => σ u - a • v) Y Y :=
    he ▸ Set.mem_image2.mpr ⟨x, hx, x, hx, rfl⟩
  obtain ⟨w,hw,-⟩ := Set.mem_image2.mp ht
  obtain ⟨y,hy,hmax⟩ := max_on_set hY ⟨w,hw⟩ (fun z => ⟪x, z⟫)
  have hd : 0 < ⟪x, x⟫ - ⟪x, y⟫ := by
    have hne : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hn (h ▸ hy))
    have hpos := pow_pos (norm_pos_iff.mpr hne) 2
    rw [norm_sub_sq_real, hrX x hx, hrY y hy] at hpos
    rw [real_inner_self_eq_norm_sq, hrX x hx]
    linarith
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (2 * ‖x‖ * r / (⟪x, x⟫ - ⟪x, y⟫)) ha
  exact (not_lt_of_ge (gap_bound σ ha hX hY ⟨y,hy⟩ hrX hrY he hx
    (fun z hz => sub_le_sub_left (hmax z hz) _) n)) ((div_lt_iff₀ hd).mp hn')

/-- On finite subsets of any fixed sphere, taking all pair differences
with an isometry and a strict dilation is injective. -/
public theorem pair_difference_injective (σ : E ≃ₗᵢ[ℝ] E) {a r : ℝ} (ha : 1 < a)
    {X Y : Set E} (hX : X.Finite) (hY : Y.Finite) (hrX : ∀ z ∈ X, ‖z‖ = r)
    (hrY : ∀ z ∈ Y, ‖z‖ = r)
    (he : Set.image2 (fun u v => σ u - a • v) X X =
          Set.image2 (fun u v => σ u - a • v) Y Y) :
    X = Y :=
  Set.Subset.antisymm (subset_of_pair_eq σ ha hX hY hrX hrY he)
    (subset_of_pair_eq σ ha hY hX hrY hrX he.symm)

/-- Motion of the small orbit forces one pair difference to leave the original
set. Commutation on the orbit as a set suffices. -/
public theorem detect_motion (σ t : E ≃ₗᵢ[ℝ] E) {a r : ℝ} (ha : 1 < a)
    {X : Set E} (hX : X.Finite) (hr : ∀ z ∈ X, ‖z‖ = r)
    (hcomm : t '' (σ '' X) = σ '' (t '' X)) (hmoved : t '' X ≠ X) :
    ∃ z ∈ t '' (Set.image2 (fun u v => σ u - a • v) X X),
      z ∉ Set.image2 (fun u v => σ u - a • v) X X := by
  let S := Set.image2 (fun u v => σ u - a • v) X X
  have hS : S.Finite := Set.Finite.image2 _ hX hX
  by_contra! h
  have he : t '' S = S := Set.eq_of_subset_of_ncard_le
    (fun _ hz => h _ hz) (Set.ncard_image_of_injective S t.injective).ge hS
  apply hmoved
  have hr' : ∀ z ∈ t '' X, ‖z‖ = r := by
    rintro _ ⟨x,hx,rfl⟩
    rw [t.norm_map, hr x hx]
  apply pair_difference_injective σ ha (hX.image t) hX hr' hr
  refine Eq.trans ?_ he
  unfold S
  calc
    _ = Set.image2 (fun u v => u - a • v) (σ '' (t '' X)) (t '' X) :=
      (Set.image2_image_left _ _).symm
    _ = t '' (Set.image2 (fun u v => σ u - a • v) X X) := by
      rw [← hcomm, Set.image2_image_left, Set.image2_image_left,
          Set.image2_image_right, Set.image_image2]
      simp only [map_sub, map_smul]

end HeightGaps
