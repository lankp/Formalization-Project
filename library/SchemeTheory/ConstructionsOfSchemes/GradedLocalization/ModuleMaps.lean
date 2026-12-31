/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedLocalization/ModuleMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# The action of the degrees of a graded ring on the degrees of a graded module

A graded module over an `ℕ`-graded ring is graded by `ℤ`; `SetLike.GradedSMul` for it uses the
action of `ℕ` on `ℤ` defined here.

## Main definitions

* `DCAG.GradedLocalization.instVAddNatInt`: The grading action used for a naturally graded ring
  acting on an integer-graded module.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public section

namespace DCAG.GradedLocalization

/-- The grading action used for a naturally graded ring acting on an integer-graded module. -/
scoped instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

end DCAG.GradedLocalization
