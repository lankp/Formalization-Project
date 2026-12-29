/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RestrictModulesMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction of modules to an open subspace is a monoidal functor

Let `(X, O_X)` be a ringed space and `U` an open subset. Then the restriction functor
`DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U : Mod(O_X) ⥤ Mod(O_{X|_U})` is a
monoidal functor for the tensor product of sheaves of modules on each side.

## Main definitions

* `DCAG.Cohomology.LeftDualPerfect.restrictModulesRing_monoidal`: the monoidal structure on
  `DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U`, for
  `DCAG.PullbackMonoidalSheaf.monoidalCategory` on each side.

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

/-- The restriction of sheaves of modules from a ringed space `X` to an open subspace `U` is a
monoidal functor, for `DCAG.PullbackMonoidalSheaf.monoidalCategory` on each side. -/
@[instance_reducible, sga "4 IV 13.4" "special case"]
def restrictModulesRing_monoidal (X : RingedSpace.{u, u}) (U : Opens X) :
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
