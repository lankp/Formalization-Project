/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedLocalization/ModuleMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names; the instance is global; a lemma added.
-/
module

public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# The action of the degrees of a graded ring on the degrees of a graded module

A graded module over an `ℕ`-graded ring is graded by `ℤ`; `SetLike.GradedSMul` for it uses the
action of `ℕ` on `ℤ` by addition.

## Main definitions

* `Nat.instVAddInt`: the action of `ℕ` on `ℤ` by addition.

## Main results

* `Nat.vadd_int`: `n +ᵥ z = n + z`.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public section

/-- The action of `ℕ` on `ℤ` by addition: the degree of a homogeneous element of a graded ring
adds to that of a homogeneous element of a graded module. -/
instance Nat.instVAddInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

/-- The action of `n : ℕ` on `z : ℤ` is `n + z`. -/
@[simp]
theorem Nat.vadd_int (n : ℕ) (z : ℤ) : n +ᵥ z = (n : ℤ) + z := rfl
