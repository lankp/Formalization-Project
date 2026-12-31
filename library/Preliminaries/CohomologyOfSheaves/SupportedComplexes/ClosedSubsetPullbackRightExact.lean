/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPullbackRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Right exactness of module pullback

Pullback of sheaves of modules along a morphism of ringed spaces is a left adjoint, so it preserves
colimits.

## Main results

* `RingedSpaceModuleAdjunction.preservesColimits_modulePullback`: pullback preserves all colimits.
* `RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback`: it is right exact.

## References

* [SGA 4, IV 13.6]
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Pullback of sheaves of modules along a morphism of ringed spaces preserves all colimits. -/
@[sga "4 IV 13.6" "ringed spaces, u*", stacks 01AJ "(2)"]
theorem preservesColimits_modulePullback : PreservesColimits (modulePullback f) :=
  (modulePullbackPushforwardAdjunction f).leftAdjoint_preservesColimits

/-- Pullback of sheaves of modules along a morphism of ringed spaces preserves finite colimits. -/
theorem preservesFiniteColimits_modulePullback :
    PreservesFiniteColimits (modulePullback f) :=
  have := preservesColimits_modulePullback f
  inferInstance

end RingedSpaceModuleAdjunction

end
