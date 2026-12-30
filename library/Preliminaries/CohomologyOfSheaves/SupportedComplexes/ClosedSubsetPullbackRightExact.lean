/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPullbackRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Right exactness of module pullback

Pullback of sheaves of modules along any morphism of ringed spaces,
`RingedSpaceModuleAdjunction.modulePullback`, is a left adjoint, hence preserves all colimits.
Consequently it is an exact functor, in the sense of membership of `CategoryTheory.exactFunctor`,
as soon as it preserves finite limits; in particular this holds for the pullback along the
inclusion of a closed subset.

## Main results

* `RingedSpaceModuleAdjunction.preservesColimits_modulePullback`: pullback of sheaves of modules
  along any morphism of ringed spaces preserves all colimits.
* `RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback`: it preserves finite
  colimits.

## References

* [Stacks Project, Tag 0AEF](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **Pullback of sheaves of modules along a morphism of ringed spaces preserves all colimits.** -/
@[sga "4 IV 13.6" "ringed spaces, u*",
  stacks 01AJ "(2)"]
theorem preservesColimits_modulePullback : PreservesColimits (modulePullback f) :=
  (modulePullbackPushforwardAdjunction f).leftAdjoint_preservesColimits

/-- **Pullback of sheaves of modules along a morphism of ringed spaces is right exact**: it
preserves finite colimits. -/
theorem preservesFiniteColimits_modulePullback :
    PreservesFiniteColimits (modulePullback f) :=
  have := preservesColimits_modulePullback f
  inferInstance

end RingedSpaceModuleAdjunction

end
