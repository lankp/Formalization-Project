/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LeftDualIsPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualPairing
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualBoundedAbove
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualPerfectLocal
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison

/-!
# An object with a left dual is perfect

Let `M` be an object of the derived category of a ringed space `(X, O_X)` with a left dual for the
derived tensor product. Then `M` is perfect. The question is local. Near a point, `M` is a retract
of every subcomplex of a representative that contains finitely many given sections. A canonical
truncation shows that `M` is locally bounded above, and a finitely generated subcomplex of a
resolution by sums of extensions by zero that `M` is locally perfect.

## Main results

* `DCAG.Cohomology.LeftDualPerfect.isPerfect_of_exactPairing`: an object with a left dual is
  perfect.

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal DCAG.Cohomology.MonoidalDerived

universe u d

namespace DCAG.Cohomology.LeftDualPerfect

attribute [local instance] HasDerivedCategory.standard in
/-- Let `M` be an object of `D(O_X)` with a left dual `N` for the derived tensor product, given by
an exact pairing `M ⊣ N`. Then `M` is perfect. -/
theorem isPerfect_of_exactPairing (X : RingedSpace.{u, u})
    [inst : HasDerivedCategory.{d} (Mod X.sheaf)] (M N : DerivedModules X.sheaf)
    (pair : letI := derivedCategoryMonoidalCategory X; ExactPairing M N) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, d} X inst M := by
  let : HasDerivedCategory.{d} (StrictlyPerfect.OXMod X) := inst
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect M fun x ↦ ?_
  obtain ⟨V, hxV, b, hb⟩ := exists_isLE_restrict X M N pair x
  refine ⟨V, hxV, ?_⟩
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect
    (X := X.restrict V.isOpenEmbedding) _ fun y ↦ ?_
  exact exists_isPerfect_restrict_of_isLE (X.restrict V.isOpenEmbedding) _ _
    (exactPairingRestrictOpen X V M N pair) b hb y

end DCAG.Cohomology.LeftDualPerfect
