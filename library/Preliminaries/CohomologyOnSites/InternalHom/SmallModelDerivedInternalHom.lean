/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SmallModelDerivedInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.RingedSiteSmallModel
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# The derived internal Hom through a small model of the site

Let `X` be a ringed site whose morphisms and structure sheaf lie in the universe `u` and whose
category is essentially `u`-small. Its small model `smallModel X` is a ringed site in the universe
`u` with an equivalent category of sheaves of modules, by the Comparison Lemma. This file transports
the derived internal Hom of the small model to `X`.

## Main definitions

* `AlgebraicGeometry.RingedSite.toSmallModelDerived`,
  `AlgebraicGeometry.RingedSite.fromSmallModelDerived`: the functors between the derived categories
  of `X` and of its small model.
* `AlgebraicGeometry.RingedSite.smallModelDerivedSheafHom`: the derived internal Hom `RSheafHom` of
  `X`.

## Main results

* `AlgebraicGeometry.RingedSite.smallModelDerivedSheafHomStructureSheafIso`: `RSheafHom(O, M) ≅ M`.
* `AlgebraicGeometry.RingedSite.smallModelDerivedSheafHomHomologyIso`: the cohomology sheaves of
  `RSheafHom(A, B)`.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 03A0](https://stacks.math.columbia.edu/tag/03A0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.DerivedCategoryComparisons
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe c u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The derived category of the modules on the small model is the standard one. -/
abbrev smallModelHasDerivedCategory :
    HasDerivedCategory (SheafOfModules.{u}
      (ringSheaf (smallModel X).O)) :=
  HasDerivedCategory.standard _

attribute [local instance] smallModelHasDerivedCategory

/-- The equivalence between the modules on `X` and on its small model is additive. -/
instance smallModelModulesEquiv_functor_additive : (smallModelModulesEquiv X).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

/-- The functor from the derived category of `X` to that of its small model. -/
abbrev toSmallModelDerived :
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{u}
        (ringSheaf (smallModel X).O)) :=
  (smallModelModulesEquiv X).functor.mapDerivedCategory

/-- The functor from the derived category of the small model to that of `X`. -/
abbrev fromSmallModelDerived :
    DerivedCategory (SheafOfModules.{u}
        (ringSheaf (smallModel X).O)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  (smallModelModulesEquiv X).inverse.mapDerivedCategory

/-- The composition of `toSmallModelDerived` and `fromSmallModelDerived` is the identity. -/
def fromToSmallModelDerivedIso :
    toSmallModelDerived X ⋙ fromSmallModelDerived X ≅ 𝟭 _ :=
  (mapDerivedCategoryCompIso (smallModelModulesEquiv X).functor
      (smallModelModulesEquiv X).inverse).symm ≪≫
    mapDerivedCategoryIsoOfNatIso _ _ (smallModelModulesEquiv X).unitIso.symm ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso

/-- The derived internal Hom `RSheafHom` of `X`, contravariant in the first variable: the derived
internal Hom of the small model, transported to `X`. -/
def smallModelDerivedSheafHom :
    (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
        DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  (toSmallModelDerived X).op ⋙ derivedSheafHomBifunctor (smallModel X) ⋙
    (Functor.whiskeringLeft _ _ _).obj (toSmallModelDerived X) ⋙
      (Functor.whiskeringRight _ _ _).obj (fromSmallModelDerived X)

/-- The structure sheaf of `X` corresponds to the structure sheaf of the small model. -/
def smallModelModulesEquivUnitIso :
    (smallModelModulesEquiv X).functor.obj
        (SheafOfModules.unit (ringSheaf X.O)) ≅
      SheafOfModules.unit (ringSheaf (smallModel X).O) :=
  Iso.refl _

/-- In the derived categories the structure sheaf of `X` corresponds to the structure sheaf of the
small model. -/
def toSmallModelDerivedStructureSheafIso :
    (toSmallModelDerived X).obj ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringSheaf X.O))) ≅
      derivedStructureSheaf (smallModel X) :=
  ((smallModelModulesEquiv X).functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (smallModelModulesEquivUnitIso X) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app _

/-- The isomorphism `RSheafHom(O, M) ≅ M`. -/
def smallModelDerivedSheafHomStructureSheafIso
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((smallModelDerivedSheafHom X).obj (op ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringSheaf X.O))))).obj M ≅ M :=
  (fromSmallModelDerived X).mapIso
      ((((derivedSheafHomBifunctor (smallModel X)).mapIso
        (toSmallModelDerivedStructureSheafIso X).op).app ((toSmallModelDerived X).obj M)).symm ≪≫
      derivedStructureSheafHomIso (smallModel X) _) ≪≫
    (fromToSmallModelDerivedIso X).app M

/-- The cohomology sheaves of `RSheafHom(A, B)` correspond to those of the derived internal Hom of
the small model. -/
def smallModelDerivedSheafHomHomologyIso (n : ℤ)
    (A B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (DerivedCategory.homologyFunctor _ n).obj (((smallModelDerivedSheafHom X).obj (op A)).obj B) ≅
      (smallModelModulesEquiv X).inverse.obj ((DerivedCategory.homologyFunctor _ n).obj
        (((derivedSheafHomBifunctor (smallModel X)).obj
          (op ((toSmallModelDerived X).obj A))).obj ((toSmallModelDerived X).obj B))) :=
  ((smallModelModulesEquiv X).inverse.mapDerivedCategoryHomologyIso n).app _

end AlgebraicGeometry.RingedSite

end
