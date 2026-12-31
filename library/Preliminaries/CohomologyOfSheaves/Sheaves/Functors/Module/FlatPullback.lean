/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/FlatPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback

/-!
# Direct image of injective modules along a flat morphism of ringed spaces

## Main results

* `RingedSpaceModuleAdjunction.modulePushforward_preservesInjectiveObjects`: the direct image along
  a flat morphism of ringed spaces preserves injective modules.

## References

* [Stacks Project, Tag 02N4](https://stacks.math.columbia.edu/tag/02N4)
* [Stacks Project, Tag 02N5](https://stacks.math.columbia.edu/tag/02N5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The direct image along a flat morphism of ringed spaces preserves injective modules. -/
@[stacks 02N5]
theorem modulePushforward_preservesInjectiveObjects (hf : AlgebraicGeometry.IsFlat f) :
    (modulePushforward f).PreservesInjectiveObjects :=
  preservesInjectiveObjects_of_isExact (modulePushforward f) (modulePullback f)
    (modulePullbackPushforwardAdjunction f)
    ⟨preservesFiniteLimits_modulePullback_of_isFlat f hf,
      preservesFiniteColimits_modulePullback f⟩

end RingedSpaceModuleAdjunction

end
