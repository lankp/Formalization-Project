/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/CanonicalBifunctorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison

/-!
# The two canonical derived tensor bifunctors of a ringed site agree

Let `(C, O)` be a ringed site. The derived tensor product of Stacks 06YU is packaged twice in
this development: as `DCAG.SheafOfModules.DerivedTensorProduct`, indexed by the ringed site,
and as `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`, indexed by the structure sheaf
alone. The two carry the same sixteen fields, but the structure-sheaf one hands its consumers
the construction `derivedTensorProductConstruction` and the site one the construction
`derivedTensorProductOfExact`, each opaque to the kernel (`irreducible_def`), so their
bifunctors are distinct terms. This file identifies them.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorFunctorIso`: the isomorphism
  `DCAG.SheafOfModules.derivedTensorProductFunctor X ≅
  DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.O`.
* `AlgebraicGeometry.RingedSite.derivedTensorObjIso`: its value at a pair of objects.

## Implementation notes

The isomorphism factors through `CochainComplex.KFlatBifunctor.derivedBifunctor`, which
`DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso` compares with the bifunctor of
an *arbitrary* structure-sheaf-indexed derived tensor product, using only its K-flat comparison
and the naturality of that comparison. Those two fields are shared verbatim by the
site-indexed structure, so
`DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct` is a field-by-field
reading and the comparison is applied twice, with no new descent.

No declaration here carries a Stacks tag. Both sides are the derived tensor product of Stacks
06YU, which is proved and tagged at
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct`; what this file adds is
bookkeeping internal to the development, not an assertion of the source.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.RingedSite

universe u d

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d} (Modules.{u, u, u} X)]

/-- **The canonical derived tensor bifunctor of a ringed site is the canonical derived tensor
bifunctor of its structure sheaf.** Both descend the total tensor complex of K-flat complexes
along the same localization, so each is isomorphic to
`CochainComplex.KFlatBifunctor.derivedBifunctor` and hence to the other. -/
def derivedTensorFunctorIso :
    DCAG.SheafOfModules.derivedTensorProductFunctor.{u, u, d} X ≅
      DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.O :=
  (DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso X.O
      (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u, u, d} X))).symm ≪≫
    DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso X.O
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.O)

/-- The comparison of the two canonical derived tensor bifunctors at a pair of objects of
`D(O)`. -/
def derivedTensorObjIso (A B : DerivedModules.{u, u, u, d} X) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor.{u, u, d} X).obj A).obj B ≅
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.O).obj A).obj B :=
  ((derivedTensorFunctorIso X).app A).app B

end AlgebraicGeometry.RingedSite

end
