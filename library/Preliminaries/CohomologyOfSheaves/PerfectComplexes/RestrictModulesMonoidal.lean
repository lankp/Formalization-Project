/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RestrictModulesMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf

/-!
# Restriction of modules to an open is monoidal

## Main definitions

* `DCAG.Cohomology.LeftDualPerfect.restrictModulesRingMonoidal`: the restriction of sheaves of
  modules on a ringed space to an open is monoidal, for
  `DCAG.PullbackMonoidalSheaf.monoidalCategory` on both sides.

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0E8K](https://stacks.math.columbia.edu/tag/0E8K)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Cohomology.LeftDualPerfect

/-- The restriction of sheaves of modules from a ringed space `X` to an open `U` is monoidal for
`DCAG.PullbackMonoidalSheaf.monoidalCategory` on both sides. See also [SGA 4, Expose IV, 13.4]. -/
@[instance_reducible]
def restrictModulesRingMonoidal (X : RingedSpace.{u, u}) (U : Opens X) :
    letI : MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
      DCAG.PullbackMonoidalSheaf.monoidalCategory X
    letI : MonoidalCategory
        (SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :=
      DCAG.PullbackMonoidalSheaf.monoidalCategory (X.restrict U.isOpenEmbedding)
    (DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U).Monoidal :=
  letI : MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
    DCAG.PullbackMonoidalSheaf.monoidalCategory X
  letI : MonoidalCategory
      (SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :=
    DCAG.PullbackMonoidalSheaf.monoidalCategory (X.restrict U.isOpenEmbedding)
  letI : (RingedSpaceModuleAdjunction.modulePullback
      (X.ofRestrict U.isOpenEmbedding)).Monoidal :=
    DCAG.PullbackMonoidalSheaf.pullbackMonoidal (X.ofRestrict U.isOpenEmbedding)
  Functor.Monoidal.transport
    (DCAG.Cohomology.ClosedSupportPerfect.pullbackOpenRestrictModulesIso X U)

end DCAG.Cohomology.LeftDualPerfect

end
