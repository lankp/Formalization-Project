/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules,
docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardOfSupportedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Preliminaries.Categories.Functor.FlipObjOfUncurryIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Perfect.DualTensorSheafHom
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOnSites.Perfect.Duals
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction

/-!
# The derived internal Hom on an algebraic space

Let `X` be an algebraic space.  For `P` in `D(𝒪_X)` the functor `- ⊗^L P` is left adjoint to
`R𝓗om(P, -)`.  For a perfect object `E` with dual `E^∨ = R𝓗om(E, 𝒪_X)`, the dual is perfect,
`R𝓗om(E, G) ≅ E^∨ ⊗^L G`, and `(E^∨)^∨ ≅ E`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedTensorSheafHomAdjunction`: `- ⊗^L P ⊣ R𝓗om(P, -)`
* `AlgebraicGeometry.Space.smallEtaleDerivedDual`: `E^∨ = R𝓗om(E, 𝒪_X)`
* `AlgebraicGeometry.Space.smallEtaleDerivedSheafHomIsoTensorDual`: `R𝓗om(E, G) ≅ E^∨ ⊗^L G`
* `AlgebraicGeometry.Space.smallEtaleDerivedBidualIso`: `(E^∨)^∨ ≅ E`

## Main results

* `AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedDual`

## References

* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The object `R𝓗om(P, G)` corresponds to the derived internal Hom of the images of `P` and `G` on
the model site. -/
theorem smallEtaleDerivedSheafHom_obj_obj
    (P G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj G =
      (smallEtaleModelDerivedEquivalence B S hS X).inverse.obj
        (((RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).obj
          (op ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj P))).obj
            ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj G)) := rfl

/-- The functor `- ⊗^L P` corresponds to the derived tensor product with the image of `P` on the
model site. -/
def smallEtaleDerivedTensorRightIso
    (P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedTensor B S hS X).flip.obj P ≅
      (smallEtaleModelDerivedEquivalence B S hS X).functor ⋙
        (DCAG.SheafOfModules.derivedTensorProductFunctor
          (smallEtaleModelRingedSite B S hS X.1 X.2)).flip.obj
            ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj P) ⋙
          (smallEtaleModelDerivedEquivalence B S hS X).inverse :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (smallEtaleModelDerivedEquivalence B S hS X).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.flipObjIsoOfUncurryIso (smallEtaleModelDerivedTensorIso B S hS X) P) _ ≪≫
    Functor.associator _ _ _

/-- For `P` in `D(𝒪_X)`, the functor `- ⊗^L P` is left adjoint to `R𝓗om(P, -)`. -/
def smallEtaleDerivedTensorSheafHomAdjunction
    (P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedTensor B S hS X).flip.obj P ⊣
      (smallEtaleDerivedSheafHom B S hS X).obj (op P) :=
  (((smallEtaleModelDerivedEquivalence B S hS X).toAdjunction.comp
    (RingedSite.derivedTensorSheafHomAdjunction (smallEtaleModelRingedSite B S hS X.1 X.2)
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj P))).comp
        (smallEtaleModelDerivedEquivalence B S hS X).symm.toAdjunction).ofNatIsoLeft
    (smallEtaleDerivedTensorRightIso B S hS X P).symm

/-- The equivalence with modules on the model site takes `𝒪_X` to the structure sheaf. -/
def smallEtaleModelModulesUnitIso :
    (smallEtaleModelModulesEquivalence B S hS X).functor.obj
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)) ≅
      SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O) :=
  Iso.refl _

/-- The derived equivalence with the model site takes `𝒪_X` in degree `0` to the structure sheaf in
degree `0`. -/
def smallEtaleModelDerivedStructureSheafIso :
    (smallEtaleModelDerivedEquivalence B S hS X).functor.obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X))) ≅
      RingedSite.derivedStructureSheaf (smallEtaleModelRingedSite B S hS X.1 X.2) :=
  ((smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategorySingleFunctor 0).app
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (smallEtaleModelModulesUnitIso B S hS X)

/-- The derived dual `E^∨ = R𝓗om(E, 𝒪_X)` of an object `E` of `D(𝒪_X)`. -/
abbrev smallEtaleDerivedDual
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  ((smallEtaleDerivedSheafHom B S hS X).obj (Opposite.op E)).obj
    ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)))

/-- The derived equivalence with the model site commutes with derived duals. -/
def smallEtaleModelDerivedDualIso
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleModelDerivedEquivalence B S hS X).functor.obj (smallEtaleDerivedDual B S hS X E) ≅
      RingedSite.derivedDual (smallEtaleModelRingedSite B S hS X.1 X.2)
        ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E) :=
  (smallEtaleModelDerivedEquivalence B S hS X).counitIso.app _ ≪≫
    ((RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).obj
      (Opposite.op ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E))).mapIso
        (smallEtaleModelDerivedStructureSheafIso B S hS X)

/-- The derived dual of a perfect object of `D(𝒪_X)` is perfect. -/
theorem isPerfect_smallEtaleDerivedDual
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2)
      (smallEtaleDerivedDual B S hS X E) := by
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_smallEtaleModelDerivedEquivalence_inverse_obj B S hS X _
      (RingedSite.isPerfect_derivedDual (smallEtaleModelRingedSite B S hS X.1 X.2) _
        (isPerfect_smallEtaleModelDerivedEquivalence_functor_obj B S hS X E hE)))
    ((smallEtaleModelDerivedEquivalence B S hS X).inverse.mapIso
      (((RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).obj
        (Opposite.op ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E))).mapIso
          (smallEtaleModelDerivedStructureSheafIso B S hS X)).symm)

/-- For a perfect object `E` and an object `G` of `D(𝒪_X)`, `R𝓗om(E, G) ≅ E^∨ ⊗^L G`. -/
def smallEtaleDerivedSheafHomIsoTensorDual
    (E G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    ((smallEtaleDerivedSheafHom B S hS X).obj (Opposite.op E)).obj G ≅
      ((smallEtaleDerivedTensor B S hS X).obj (smallEtaleDerivedDual B S hS X E)).obj G :=
  (smallEtaleModelDerivedEquivalence B S hS X).inverse.mapIso
      ((RingedSite.derivedDualTensorSheafHomIso (smallEtaleModelRingedSite B S hS X.1 X.2)
          ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E)
          ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj G)
          (isPerfect_smallEtaleModelDerivedEquivalence_functor_obj B S hS X E hE)).symm ≪≫
        ((DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingNatIso
          (smallEtaleModelRingedSite B S hS X.1 X.2)
          (RingedSite.canonicalRingedSiteDerivedTensorProduct
            (smallEtaleModelRingedSite B S hS X.1 X.2))).app _).app _ ≪≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor
          (smallEtaleModelRingedSite B S hS X.1 X.2)).mapIso
            (smallEtaleModelDerivedDualIso B S hS X E).symm).app _ ≪≫
        ((smallEtaleModelDerivedTensorIso B S hS X).app
          (smallEtaleDerivedDual B S hS X E, G)).symm) ≪≫
    ((smallEtaleModelDerivedEquivalence B S hS X).unitIso.app _).symm

/-- For a perfect object `E` of `D(𝒪_X)`, `(E^∨)^∨ ≅ E`. -/
def smallEtaleDerivedBidualIso
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    smallEtaleDerivedDual B S hS X (smallEtaleDerivedDual B S hS X E) ≅ E :=
  let e := smallEtaleModelDerivedEquivalence B S hS X
  let M := smallEtaleModelRingedSite B S hS X.1 X.2
  haveI := RingedSite.isIso_derivedBidual_of_isPerfect M
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct M) (e.functor.obj E)
    (isPerfect_smallEtaleModelDerivedEquivalence_functor_obj B S hS X E hE)
  e.fullyFaithfulFunctor.preimageIso
    (smallEtaleModelDerivedDualIso B S hS X (smallEtaleDerivedDual B S hS X E) ≪≫
      ((RingedSite.derivedSheafHomBifunctor M).mapIso
          (smallEtaleModelDerivedDualIso B S hS X E).op.symm).app
        (RingedSite.derivedStructureSheaf M) ≪≫
      (asIso (RingedSite.derivedBidual M (DCAG.SheafOfModules.canonicalDerivedTensorProduct M)
        (e.functor.obj E))).symm)

end AlgebraicGeometry.Space
