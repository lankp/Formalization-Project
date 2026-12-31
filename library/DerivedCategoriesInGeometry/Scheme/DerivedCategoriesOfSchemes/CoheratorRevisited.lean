/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/CoheratorRevisited.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.ModulesOnSites.Colimits
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# `D_QCoh(𝒪_X)` as a triangulated subcategory

The objects of `D(𝒪_X)` with quasi-coherent cohomology sheaves form a strictly full triangulated
subcategory `D_QCoh(𝒪_X)`, for every scheme `X`, since the quasi-coherent modules form a weak Serre
subcategory of the `𝒪_X`-modules ([Stacks, Tag 06VT]).

## Main results

* `DCAG.Duality.Coherator.derivedQuasiCoherent_isClosedUnderIsomorphisms`: `D_QCoh(𝒪_X)` is closed
  under isomorphisms.
* `DCAG.Duality.Coherator.derivedQuasiCoherent_isTriangulated`: `D_QCoh(𝒪_X)` is a triangulated
  subcategory.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated Opposite
open DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

universe w u

namespace DCAG.Duality.Coherator

variable (X : Scheme.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]

/-- `D_QCoh(𝒪_X)` is closed under isomorphisms ([Stacks, Tag 06VT]). -/
instance derivedQuasiCoherent_isClosedUnderIsomorphisms :
    (derivedQuasiCoherent X).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms
    (A := SheafOfModules.{u} X.ringCatSheaf) _ (isQuasicoherent_isWeakSerre X)

/-- **`D_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`** ([Stacks, Tag 06VT] and [Stacks, Tag
06UP]). -/
instance derivedQuasiCoherent_isTriangulated : (derivedQuasiCoherent X).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated
    (A := SheafOfModules.{u} X.ringCatSheaf) _ (isQuasicoherent_isWeakSerre X)

end DCAG.Duality.Coherator

end
