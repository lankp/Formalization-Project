/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SingleModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import Preliminaries.DerivedCategories.FinitelyBuilt

/-!
# Coherent modules as bounded coherent objects

A coherent module on a Noetherian algebraic space, placed in degree zero, is an object of
$D^b_{coh}$.  For a closed immersion $i : Z \to X$ the direct image $i_*\mathcal{O}_Z$ is coherent
and represents $\mathbf{R}i_*\mathcal{O}_Z$, which is therefore in $D^b_{coh}(X)$.

## Main results

* `DCAG.BaseChange.dbCohC_singleFunctor_obj`: a coherent module in degree zero.
* `DCAG.BaseChange.dbCoh_push_structureObj_of_isClosedImmersion`: the direct image of the
  structure sheaf along a closed immersion.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A coherent module placed in degree zero is a bounded object with coherent cohomology. -/
theorem dbCohC_singleFunctor_obj {X : AlgebraicSpaces B S hS}
    {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : IsCoherent B S hS X.1 X.2 M) :
    DbCohC X ((DerivedCategory.singleFunctor _ 0).obj M) :=
  ⟨DerivedCategoryB.isBounded_singleFunctor_obj 0 M,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_isCoherent B S hS X.1 X.2)
      0 hM⟩

/-- For a closed immersion $i : Z \to X$ into a Noetherian algebraic space, $i_*$ is exact
([Stacks, Tag 04CJ]), so $\mathbf{R}i_*\mathcal{O}_Z = i_*\mathcal{O}_Z$.  This is a coherent
module, so it lies in $D^b_{coh}(X)$. -/
theorem dbCoh_push_structureObj_of_isClosedImmersion
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) : DbCoh X
      ((push i).obj (IntegralTransform.structureObj Z)) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (DbCohC X) :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (isWeakSerre_isCoherent B S hS X.1 X.2)
  refine (dbCoh_iff_of_isNoetherian hX _).2 (ObjectProperty.prop_of_iso (DbCohC X)
    ((DCAG.Examples.Elliptic.singlePushIso i hi).app _).symm ?_)
  exact dbCohC_singleFunctor_obj (isCoherent_structureSheafPushforward B S hS hX.2.2 i hi)

end DCAG.BaseChange
