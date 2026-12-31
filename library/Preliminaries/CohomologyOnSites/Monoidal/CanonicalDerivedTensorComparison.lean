/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/CanonicalDerivedTensorComparison.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/CanonicalDerivedTensorKFlat.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/InterfaceDerivedTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on the canonical
derived tensor product of three files; shorter proofs and docstrings.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.KFlatComplexes
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.DerivedTensorIsoComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The canonical derived tensor product and the tensor product of `D(O)`

Let `(C, O)` be a small ringed site. The canonical derived tensor product
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct` is isomorphic to the derived functor
of `- ⊗_O -`, and so to the tensor product of the monoidal category `D(O)`.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso`: every derived tensor product is
  the derived functor of `- ⊗_O -`.
* `DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso`: the tensor product of `D(O)` is
  the canonical derived tensor product.
* `DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso`: the canonical derived tensor
  products for the ringed site and for its structure sheaf are isomorphic.

## Main results

* `DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso_hom_app_app`: the isomorphism on
  K-flat complexes.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe d u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

attribute [local instance] monoidalCategoryMod symmetricCategoryMod monoidalPreadditiveMod
  monoidalComplexes kFlatQ_isLocalization kFlatQLeft_isLocalization

section

variable (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R)

/-- The bifunctor of a derived tensor product is the derived functor of `- ⊗_O -`. -/
def derivedBifunctorTensorIso : derivedBifunctor (curriedTensor (Mod R)) ≅ T.tensor :=
  derivedBifunctorIsoOfComparison R T.tensor T.comparison T.comparison_naturality

/-- The isomorphism `derivedBifunctorTensorIso` on K-flat complexes. -/
theorem derivedBifunctorTensorIso_hom_app_app (K L : Complexes R)
    (hK : DCAG.SheafOfModules.IsKFlat R K) (hL : DCAG.SheafOfModules.IsKFlat R L) :
    ((derivedBifunctorTensorIso R T).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      (comparisonRight (curriedTensor (Mod R)) K L hL).hom ≫ (T.comparison K L hK hL).inv :=
  derivedBifunctorIsoOfComparison_hom_app_app R T.tensor T.comparison T.comparison_naturality K L
    hK hL

end

/-- The canonical derived tensor product is the derived functor of `- ⊗_O -`. -/
def canonicalTensorIso :
    derivedBifunctor (curriedTensor (Mod R)) ≅
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor :=
  derivedBifunctorTensorIso R (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R)

/-- The tensor product of the monoidal category `D(O)` is the canonical derived tensor product. -/
def monoidalTensorCanonicalIso :
    @curriedTensor (DerivedModules R) _ (derivedMonoidal R) ≅
      DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor R :=
  derivedTensorBifunctorIso R ≪≫ canonicalTensorIso R

section

variable (K L : Complexes R) (hK : CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Mod R)) K)
  (hL : CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Mod R)) L)

/-- On K-flat complexes the isomorphism `monoidalTensorCanonicalIso` is the composite of the two
isomorphisms with the total complex of `- ⊗_O -`. -/
theorem monoidalTensorCanonicalIso_hom_app_app :
    letI := derivedMonoidal R
    ((monoidalTensorCanonicalIso R).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      (CochainComplex.KFlatMonoidal.derivedTensorIso (Mod R) (exists_kFlat_resolution R)
          hK hL).hom ≫
        ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison K L
          hK hL).inv := by
  have h := derivedBifunctorTensorIso_hom_app_app R
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R) K L hK hL
  have h' := CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso_hom_app_app_comp_comparisonRight
    (Mod R) (exists_kFlat_resolution R) hK hL
  exact (congrArg (_ ≫ ·) h).trans ((reassoc_of% h') _)

/-- The inverse of `monoidalTensorCanonicalIso` on K-flat complexes. -/
theorem monoidalTensorCanonicalIso_inv_app_app :
    letI := derivedMonoidal R
    ((monoidalTensorCanonicalIso R).inv.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison K L
          hK hL).hom ≫
        (CochainComplex.KFlatMonoidal.derivedTensorIso (Mod R) (exists_kFlat_resolution R)
          hK hL).inv := by
  let := derivedMonoidal R
  refine Iso.inv_ext (f := ((monoidalTensorCanonicalIso R).app (DerivedCategory.Q.obj K)).app
    (DerivedCategory.Q.obj L)) ?_
  exact (congrArg (· ≫ _) (monoidalTensorCanonicalIso_hom_app_app R K L hK hL)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
      (Iso.hom_inv_id _)))

end

/-- The canonical derived tensor product for a ringed site is isomorphic to the one for its
structure sheaf. -/
def interfaceTensorCanonicalIso (X : AlgebraicGeometry.RingedSite.{u, u, u})
    [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{d} (Mod X.O)] :
    DCAG.SheafOfModules.derivedTensorProductFunctor X ≅
      DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.O :=
  (interfaceDerivedBifunctorTensorIso X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X)).symm ≪≫ canonicalTensorIso X.O

end DCAG.SheafOfModules.DerivedMonoidal

end
