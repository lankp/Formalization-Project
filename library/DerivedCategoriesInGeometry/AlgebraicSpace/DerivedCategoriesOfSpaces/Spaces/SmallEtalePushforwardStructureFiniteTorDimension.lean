/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePushforwardStructureFiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceComp
public import Preliminaries.CohomologyOnSites.TorAmplitude.DerivedPullbackOfToposHomTorAmplitude
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal

/-!
# The direct image of the structure sheaf has finite Tor dimension after base change

Let `g : U' ⟶ U` be a morphism of affine schemes with rings `R ⟶ R'`, `X` an algebraic space over
`U` and `g' : X' ⟶ X` the base change of `g`. Suppose that `X` and `U'` are Tor independent over `U`
and that `R'` has finite Tor dimension over `R`. Then `Rg'_* 𝒪_{X'}` is the derived pullback of
`Rg_* 𝒪_{U'}`, and both have finite Tor dimension.

## Main results

* `AlgebraicGeometry.Space.hasTorAmplitude_smallEtaleDerivedModulePullback`: the derived pullback
  preserves Tor amplitude.
* `hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap`: `Rg_* 𝒪_{U'}` has
  finite Tor dimension.
* `hasFiniteTorDimension_derivedPushforward_structureDerived_of_torIndependent`: `Rg'_* 𝒪_{X'}` has
  finite Tor dimension.
* `hasFiniteTorDimension_smallEtaleModel_derivedPushforward_structureDerived`: the same on the small
  model of the étale site of `X`.

## References

* [Stacks Project, Tag 0E4S](https://stacks.math.columbia.edu/tag/0E4S)
* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
* [Stacks Project, Tag 08E9](https://stacks.math.columbia.edu/tag/08E9)
* [Stacks Project, Tag 08H5](https://stacks.math.columbia.edu/tag/08H5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)
open DCAG.SheafOfModules DCAG.SheafOfModules.DerivedTensorProduct

universe u

/- `SheafOfModules.hasBinBiprod`, brought into scope by the base version of
`AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude`'s imports, gives a
second
route to the biproducts of sheaves of modules and leaves the module universe stuck at
`max ?v ?w =?= u`. -/
attribute [-instance] SheafOfModules.hasBinBiprod

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The derived pullback -/

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces. If `E` in `D(𝒪_Y)` has Tor amplitude in `[a,
b]`, then so has `Lf^* E`. -/
theorem hasTorAmplitude_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (T : DerivedTensorProduct (smallEtaleRingedSite B S hS Y.1 Y.2))
    (T' : DerivedTensorProduct (smallEtaleRingedSite B S hS X.1 X.2))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (a b : ℤ)
    (h : HasTorAmplitude T E a b) :
    HasTorAmplitude T' ((smallEtaleDerivedModulePullback B S hS f).obj E) a b :=
  hasTorAmplitude_derivedPullbackOfToposHom.{u, u + 1, u, u, u + 1, u}
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f) T T' E a b h

/-! ### The small model -/

/-- The equivalence of derived categories with the small model preserves Tor amplitude. -/
theorem hasTorAmplitude_smallEtaleModelDerivedEquivalence_functor_obj (X : AlgebraicSpaces B S hS)
    (T : DerivedTensorProduct (smallEtaleRingedSite B S hS X.1 X.2))
    (T' : DerivedTensorProduct (smallEtaleModelRingedSite B S hS X.1 X.2))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) (a b : ℤ)
    (h : HasTorAmplitude T E a b) :
    HasTorAmplitude T' ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E) a b :=
  (hasTorAmplitude_derivedPullbackOfToposHom (smallEtaleModelRingedToposHom B S hS X) T T' E a b
    h).of_iso ((smallEtaleModelDerivedPullbackIso B S hS X).app E)

/-- The equivalence of derived categories with the small model preserves finite Tor dimension. -/
theorem hasFiniteTorDimension_smallEtaleModelDerivedEquivalence_functor_obj
    (X : AlgebraicSpaces B S hS)
    (T : DerivedTensorProduct (smallEtaleRingedSite B S hS X.1 X.2))
    (T' : DerivedTensorProduct (smallEtaleModelRingedSite B S hS X.1 X.2))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (h : HasFiniteTorDimension T E) :
    HasFiniteTorDimension T' ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, hasTorAmplitude_smallEtaleModelDerivedEquivalence_functor_obj B S hS X T T' E a b h⟩

/-! ### Morphisms of affine schemes -/

section Affine

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- A morphism of affine schemes gives an affine morphism of algebraic spaces. -/
theorem isAffineHom_representedSpaceMap :
    IsAffineHom B S hS (representedSpaceMap B S hS g).hom :=
  isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS U' inferInstance)
    (isAffineSpace_yoneda B S hS U inferInstance)

/-- Let `g : U' ⟶ U` be a morphism of affine schemes whose ring map has finite Tor dimension. Then
`Rg_* 𝒪_{U'}` has finite Tor dimension. -/
theorem hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom) :
    HasFiniteTorDimension
      (smallEtaleDerivedTensorProduct B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
      ((derivedModulePushforward B S hS (representedSpaceMap B S hS g)).obj
        (structureDerived ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩)) := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  obtain ⟨a, b, h⟩ := hR
  have hg := isAffineHom_representedSpaceMap B S hS g
  have hT := isIso_representedAffineTransportUnit B S hS g hg
    ((DerivedCategory.singleFunctor
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) 0).obj
      (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)))
  refine ⟨a, b, ((hasTorAmplitude_representedAffineDerivedAssociated_iff B S hS U _ a b).2
    h).of_iso ?_⟩
  refine (representedAffineDerivedAssociated B S hS U).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso
        (@id (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
              Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) ≅
            (ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom).obj
              (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)
                Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)))
          (DCAG.TorAmplitude.FaithfullyFlat.restrictScalarsSelfEquiv
            Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
            Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)).toModuleIso.symm) ≪≫
      (((ModuleCat.restrictScalars
        (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategorySingleFunctor 0).app
          _).symm) ≪≫
    @asIso _ _ _ _ (representedAffineTransportUnit B S hS g _) hT ≪≫ ?_
  exact (derivedModulePushforward B S hS (representedSpaceMap B S hS g)).mapIso
    (representedAffineDerivedAssociatedSingleUnitIso B S hS U' 0)

end Affine

/-! ### Base change -/

section BaseChange

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] {X X' : AlgebraicSpaces B S hS}
  (g : U' ⟶ U) (f : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
  (f' : X' ⟶ ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩) (g' : X' ⟶ X)

/-- Let `g : U' ⟶ U` be a morphism of affine schemes whose ring map has finite Tor dimension, `X` an
algebraic space over `U` that is Tor independent of `U'`, and `g' : X' ⟶ X` the base change of `g`.
Then `Rg'_* 𝒪_{X'}` has finite Tor dimension. -/
theorem hasFiniteTorDimension_derivedPushforward_structureDerived_of_torIndependent
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g))
    (hTor : TorIndependent X.2 (isAlgebraicSpace_yoneda B S hS U')
      (isAlgebraicSpace_yoneda B S hS U) f.hom (representedSpaceMap B S hS g).hom)
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom)
    (T : DerivedTensorProduct (smallEtaleRingedSite B S hS X.1 X.2)) :
    HasFiniteTorDimension T
      ((derivedPushforward (X := smallEtaleRingedTopos B S hS X')
        (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS g')).obj
          (structureDerived X')) := by
  have hg := isAffineHom_representedSpaceMap B S hS g
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS
    (representedSpaceMap B S hS g) f g' f' sq.flip (isQuasiCompact_of_isAffineHom_hom _ hg)
    (isQuasiSeparated_of_isAffineHom_hom _ hg) hTor.symm
    (structureDerived ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩)
    (qcohDerived_singleFunctor_structureModule (X := yoneda.obj U')
      (hX := isAlgebraicSpace_yoneda B S hS U'))
  obtain ⟨a, b, h⟩ :=
    hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap B S hS g hR
  refine ⟨a, b, (hasTorAmplitude_smallEtaleDerivedModulePullback B S hS f _ T _ a b h).of_iso
    (@asIso _ _ _ _ (smallEtaleDerivedModuleBaseChangeMap B S hS (representedSpaceMap B S hS g) f g'
      f' sq.flip.w (structureDerived ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩)) hbc ≪≫
    (derivedPushforward (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS g')).mapIso
        (smallEtaleDerivedModulePullbackUnitIso f'))⟩

/-- In the situation of
`hasFiniteTorDimension_derivedPushforward_structureDerived_of_torIndependent`, the image of `Rg'_*
𝒪_{X'}` in the derived category of the small model has finite Tor dimension. -/
theorem hasFiniteTorDimension_smallEtaleModel_derivedPushforward_structureDerived
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g))
    (hTor : TorIndependent X.2 (isAlgebraicSpace_yoneda B S hS U')
      (isAlgebraicSpace_yoneda B S hS U) f.hom (representedSpaceMap B S hS g).hom)
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom)
    (T' : DerivedTensorProduct (smallEtaleModelRingedSite B S hS X.1 X.2)) :
    HasFiniteTorDimension T'
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS X')
          (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS g')).obj
            (structureDerived X'))) :=
  hasFiniteTorDimension_smallEtaleModelDerivedEquivalence_functor_obj B S hS X
    (smallEtaleDerivedTensorProduct B S hS X) T' _
    (hasFiniteTorDimension_derivedPushforward_structureDerived_of_torIndependent B S hS g f f' g'
      sq hTor hR _)

/-- The theorem `hasFiniteTorDimension_smallEtaleModel_derivedPushforward_structureDerived` for the
canonical derived tensor product of the model. -/
theorem hasFiniteTorDimension_canonical_smallEtaleModel_derivedPushforward_structureDerived
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g))
    (hTor : TorIndependent X.2 (isAlgebraicSpace_yoneda B S hS U')
      (isAlgebraicSpace_yoneda B S hS U) f.hom (representedSpaceMap B S hS g).hom)
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom) :
    HasFiniteTorDimension
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS X.1 X.2))
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS X')
          (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS g')).obj
            (structureDerived X'))) :=
  hasFiniteTorDimension_smallEtaleModel_derivedPushforward_structureDerived B S hS g f f' g' sq
    hTor hR _

end BaseChange

end AlgebraicGeometry.Space

end
