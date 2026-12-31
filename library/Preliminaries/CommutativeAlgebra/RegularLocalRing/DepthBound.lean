/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/DepthBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic

/-!
# The depth of a regular local ring

## Main results

* `IsRegularLocalRing.depth_eq_ringKrullDim`: `depth_𝔪(R) = dim R` for a regular local ring `R`.

## References

* [Stacks Project, Tag 00NQ](https://stacks.math.columbia.edu/tag/00NQ)
-/

@[expose] public section

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

/-- The depth of a regular local ring is its Krull dimension. -/
theorem depth_eq_ringKrullDim :
    ((Module.depth R (IsLocalRing.maximalIdeal R) R : ℕ∞) : WithBot ℕ∞) = ringKrullDim R :=
  (isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2

end IsRegularLocalRing
