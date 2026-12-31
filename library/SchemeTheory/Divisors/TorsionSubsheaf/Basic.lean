/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TorsionSubsheaf/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Torsion elements

## Main definitions

* `IsTorsionElement`: an element of a module that some nonzero scalar annihilates.

## References

* [Stacks Project, Tag 0AXT](https://stacks.math.columbia.edu/tag/0AXT)
* [Stacks Project, Tag 0AVR](https://stacks.math.columbia.edu/tag/0AVR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.TorsionSubsheaf

variable {X : Scheme.{u}}

/-- An element `m` of a module over a commutative ring is a *torsion element* if it is
annihilated by a nonzero scalar. -/
def IsTorsionElement {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) : Prop :=
  ∃ r : R, r ≠ 0 ∧ r • m = 0

end DCAG.AlgebraicGeometry.TorsionSubsheaf
