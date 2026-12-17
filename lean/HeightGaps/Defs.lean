-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Algebra.Module.Defs

/-!
# Definitions

The one notion that the formalized statements name: the set of all pair differences
`S = σ O - [a] O` of Section 3.2, read in a real vector space.
-/

@[expose] public section

noncomputable section

namespace HeightGaps

/-- Section 3.2: the set of all pair differences `σ x - a • y` with `x, y ∈ X`
(the set `S = σ O - [a] O`, read on classes modulo torsion). -/
def pairDiff {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : V → V) (a : ℝ) (X : Set V) :
    Set V :=
  Set.image2 (fun x y => σ x - a • y) X X

end HeightGaps
