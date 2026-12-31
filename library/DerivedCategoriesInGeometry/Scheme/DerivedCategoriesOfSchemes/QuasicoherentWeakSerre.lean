/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# `D_QCoh(𝒪_X)` is triangulated, at any model of the derived category

For a scheme `X`, `D_QCoh(𝒪_X)` is AxiomMath's full subcategory
`DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)` of
`D(𝒪_X)` on the complexes with quasi-coherent cohomology sheaves.  This file states that it is a
triangulated subcategory closed under isomorphisms, for the category written `X.Modules` and at
any model of its derived category.  AxiomMath states these facts at other spellings or models:

* triangulated:
  `DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.derivedQuasicoherent_isTriangulated`
  (`X.Modules`, AxiomMath's locally small model) and
  `DCAG.AlgebraicGeometry.QuasicoherentDerived.isTriangulated_derivedQuasicoherent`
  (`SheafOfModules X.ringCatSheaf`, any model);
* closed under isomorphisms:
  `DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isClosedUnderIsomorphisms_derivedQuasicoherent`
  (`X.Modules`, the locally small model, in
  `library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/Exactness.lean`) and
  `DerivedCategoryB.isClosedUnderIsomorphisms_derivedCategoryB` (any spelling and model, in
  `StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/DerivedQuasicoherentCohomology.lean`),
  both in modules outside the AxiomMath modules of the second tier
  (`scripts/axiommath/spaces-imports.txt`).

Both proofs apply AxiomMath's theorems for a weak Serre subcategory to the weak Serre property of
quasi-coherent modules
(`DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre`).

## Main results

In the namespace `DCAG.AlgebraicGeometry.QuasicoherentWeakSerre`:

* `instIsTriangulatedDerivedCategoryBModules`: `D_QCoh(𝒪_X)` is a triangulated subcategory of
  `D(𝒪_X)`;
* `instIsClosedUnderIsomorphismsDerivedCategoryBModules`: it is closed under isomorphisms.

## Implementation notes

The two spellings `X.Modules` and `SheafOfModules X.ringCatSheaf` of the category of
`𝒪_X`-modules are definitionally equal, but instance search does not identify their instances;
the instances here are for `X.Modules`, so that they combine with those of the other object
properties of `X.Modules` (for instance a kernel of
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`).

## References

* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
* [Stacks Project, Tag 01IE](https://stacks.math.columbia.edu/tag/01IE)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

universe u w

variable (X : Scheme.{u})

variable [HasDerivedCategory.{w} X.Modules]

/-- `D_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)` (Stacks 06UQ), at any model of the
derived category. -/
instance instIsTriangulatedDerivedCategoryBModules :
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isQuasicoherent_isWeakSerre X)

/-- `D_QCoh(𝒪_X)` is closed under isomorphisms, at any model of the derived category. -/
instance instIsClosedUnderIsomorphismsDerivedCategoryBModules :
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _ (isQuasicoherent_isWeakSerre X)

end DCAG.AlgebraicGeometry.QuasicoherentWeakSerre
