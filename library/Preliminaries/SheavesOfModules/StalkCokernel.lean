/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Colimits

/-!
# The stalk of a sheaf of modules preserves finite colimits

## Main results

* `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesSmallestColimits`: the stalk preserves
  colimits indexed by categories in `Type 0`, cokernels among them.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk preserves colimits indexed by categories in `Type 0`.
`stalkFunctor_preservesColimits` is the statement for the universe of the modules. -/
instance stalkFunctor_preservesSmallestColimits :
    PreservesColimitsOfSize.{0, 0} (stalkFunctor 𝒪 x) :=
  preservesSmallestColimits_of_preservesColimits _

end AlgebraicGeometry.SheafOfModules

end
