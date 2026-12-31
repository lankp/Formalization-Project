/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Smooth
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs

/-!
# Smooth ring maps are syntomic

A smooth ring map is syntomic, and `Spec S` is covered by basic open subsets on which it is standard
smooth.

## References

* [Stacks Project, Tag 00TA](https://stacks.math.columbia.edu/tag/00TA)
-/

@[expose] public section

namespace Algebra.Smooth

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- A smooth algebra is syntomic. -/
theorem syntomic [Smooth R S] : Syntomic R S where
  isLocalCompleteIntersection_fiber p _ := isLocalCompleteIntersection_of_smooth _ _

end Algebra.Smooth
