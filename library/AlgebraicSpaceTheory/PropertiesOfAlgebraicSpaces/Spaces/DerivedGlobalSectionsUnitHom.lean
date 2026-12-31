/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedGlobalSectionsUnitHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocalHigher
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.CompactGeneration.SquareQcqs
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedGlobalSectionsAtModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedIsoLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.Categories.Adjunction.InternalHomTrace
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapSndBaseChange
public import Preliminaries.Categories.Adjunction.RightAdjointBaseChange
public import Preliminaries.Categories.Functor.FlipObjOfUncurryIso
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.CohomologyOnSites.DerivedPushforward.MorphismsToDirectImageOfKInjective
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.SheafTensorColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLawNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.CohomologyOnSites.Perfect.DualTensorSheafHom
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOnSites.Perfect.Duals
public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongAnEquivalence
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.ExcisionGluing
public import Preliminaries.DerivedCategories.HomBicomplexCohomology
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.Devissage.CompactGeneratedNatTransLocallySmall
public import Preliminaries.MoreOnAlgebra.Devissage.IsoLocusOfNatTrans
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.Ext.CorepresentedHomotopyComparison
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceTensor

/-!
# The cohomology of `RΓ(X, -)` as morphisms out of the structure sheaf

For an algebraic space `X` and `A ∈ D(𝒪_X)`, `H^0(X, A) = H^0(RΓ(X, A))` is the group of morphisms
`𝒪_X[0] ⟶ A` of `D(𝒪_X)`, naturally in `A`.
-/

@[expose] public noncomputable section

attribute [local instance] ModuleCat.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory
attribute [local instance] isGrothendieckAbelian_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- The structure sheaf of `X` as an `𝒪_X`-module on the small étale site. -/
abbrev unitModuleSmallEtale : Modules.{u, u} B S hS X.1 X.2 :=
  SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- The abelian group of global sections of an `𝒪_X`-module. -/
abbrev moduleGlobalSectionsSmallEtaleAb :
    Modules.{u, u} B S hS X.1 X.2 ⥤ AddCommGrpCat.{u + 1} :=
  moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2 ⋙
    forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) AddCommGrpCat.{u + 1}

/-- `Hom(𝒪_X, F) ≅ Γ(X, F)`, naturally in the `𝒪_X`-module `F`. -/
def unitCoyonedaGlobalSectionsIso :
    preadditiveCoyoneda.obj (op (unitModuleSmallEtale X)) ≅ moduleGlobalSectionsSmallEtaleAb X :=
  coyonedaUnitGlobalSectionsIso _

/-- `L ↦ H^0(Γ(X, L))` on the homotopy category of `𝒪_X`-modules, in abelian groups. -/
abbrev globalSectionsZeroHomologyHomotopy :
    HomotopyCategory (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) ⥤ AddCommGrpCat.{u + 1} :=
  DCAG.Cohomology.Corepresented.homotopyHomologyFunctor.{u + 1}
    (moduleGlobalSectionsSmallEtaleAb X) 0

/-- The functor `H^0(X, -) = H^0(RΓ(X, -))` from `D(𝒪_X)` to abelian groups. -/
abbrev globalSectionsZeroHomology :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤ AddCommGrpCat.{u + 1} :=
  derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2 ⋙
    DerivedCategory.homologyFunctor
      (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) 0 ⋙
    forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) AddCommGrpCat.{u + 1} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u + 1}

/-- `Hom(𝒪_X[0], -)` on `D(𝒪_X)`. -/
abbrev unitDerivedHom :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤ AddCommGrpCat.{u + 1} :=
  shiftFunctor (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (0 : ℤ) ⋙
    preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor _ 0).obj
      (unitModuleSmallEtale X))) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1}

/-- The natural map from `H^0(Γ(X, L))` to `Hom(𝒪_X[0], L)`. -/
abbrev unitDerivedHomUnit :
    globalSectionsZeroHomologyHomotopy X ⟶ DerivedCategory.Qh ⋙ unitDerivedHom X :=
  DCAG.Cohomology.Corepresented.homotopyComparison.{u + 1} (moduleGlobalSectionsSmallEtaleAb X)
    (unitModuleSmallEtale X) (unitCoyonedaGlobalSectionsIso X) 0

/-- `Γ(X, -)` on the homotopy category, followed by the localization. -/
abbrev globalSectionsHomotopyQh :
    HomotopyCategory (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) :=
  (moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- For a complex `L` of `𝒪_X`-modules, `H^0(Γ(X, L))` is the abelian group underlying `H^0` of
`Γ(X, L)` in the derived category of `Γ(X, 𝒪_X)`-modules. -/
def globalSectionsZeroHomologyHomotopyIso :
    HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ globalSectionsZeroHomologyHomotopy X ≅
      HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ globalSectionsHomotopyQh X ⋙
        DerivedCategory.homologyFunctor
          (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) 0 ⋙
        forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))
          AddCommGrpCat.{u + 1} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1} :=
  DCAG.Cohomology.Corepresented.quotientCompHomotopyHomologyIso.{u + 1}
      (moduleGlobalSectionsSmallEtaleAb X) 0 ≪≫
    Functor.isoWhiskerLeft
      ((moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (Functor.isoWhiskerRight
        ((forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))
          AddCommGrpCat.{u + 1}).mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) 0)
        AddCommGrpCat.uliftFunctor.{u + 1, u + 1}) ≪≫
    Functor.isoWhiskerLeft
      ((moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (Functor.isoWhiskerRight
        (DerivedCategory.homologyFunctorFactors
          (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) 0).symm
        (forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))
          AddCommGrpCat.{u + 1} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1})) ≪≫
    Functor.isoWhiskerRight
      (((moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2).mapHomologicalComplex
          (ComplexShape.up ℤ)).isoWhiskerLeft
          (DerivedCategory.quotientCompQhIso
            (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))).symm ≪≫
        Functor.isoWhiskerRight
          ((moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).symm DerivedCategory.Qh)
      (DerivedCategory.homologyFunctor
          (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) 0 ⋙
        forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))
          AddCommGrpCat.{u + 1} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1})

/-- The natural map from `H^0(Γ(X, L))` to `H^0(X, L)`, induced by the unit `Γ(X, L) ⟶ RΓ(X, L)`. -/
def globalSectionsZeroHomologyUnit :
    globalSectionsZeroHomologyHomotopy X ⟶ DerivedCategory.Qh ⋙ globalSectionsZeroHomology X :=
  Quotient.natTransLift _ ((globalSectionsZeroHomologyHomotopyIso X).hom ≫
    Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
      (Functor.whiskerRight ((globalSectionsHomotopyQh X).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)))
        (DerivedCategory.homologyFunctor
            (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) 0 ⋙
          forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))
            AddCommGrpCat.{u + 1} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1})))

/-- The component of `globalSectionsZeroHomologyUnit` at a complex `L` is
`globalSectionsZeroHomologyHomotopyIso`, followed by `H^0` of the unit of `RΓ(X, -)`. -/
theorem globalSectionsZeroHomologyUnit_app_quotient
    (L : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    (globalSectionsZeroHomologyUnit X).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L) =
      (globalSectionsZeroHomologyHomotopyIso X).hom.app L ≫
        (DerivedCategory.homologyFunctor
            (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) 0 ⋙
          forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2))
            AddCommGrpCat.{u + 1} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1}).map
          (((globalSectionsHomotopyQh X).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L)) :=
  rfl

/-- `L ↦ H^0(Γ(X, L))` has a right derived functor. -/
instance hasRightDerivedFunctor_globalSectionsZeroHomologyHomotopy :
    (globalSectionsZeroHomologyHomotopy X).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  open Functor in
  have := (hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
    _, _, 0, _, _, 0} (globalSectionsZeroHomologyHomotopy X)
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
      (C := Modules.{u, u} B S hS X.1 X.2))).1
  inferInstance

/-- `Hom(𝒪_X[0], -)` is a right derived functor of `L ↦ H^0(Γ(X, L))`. -/
instance isRightDerivedFunctor_unitDerivedHom :
    (unitDerivedHom X).IsRightDerivedFunctor (unitDerivedHomUnit X)
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  DCAG.Injectives.rightDerived_of_kInjective_units _ _ _ fun _ _ ↦ inferInstance

/-- `H^0(X, -)` is a right derived functor of `L ↦ H^0(Γ(X, L))`. -/
instance isRightDerivedFunctor_globalSectionsZeroHomology :
    (globalSectionsZeroHomology X).IsRightDerivedFunctor (globalSectionsZeroHomologyUnit X)
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) := by
  refine DCAG.Injectives.rightDerived_of_kInjective_units _ _ _ fun I _ ↦ ?_
  have h := DCAG.Injectives.rightDerivedUnit_isIso_at_kInjective (globalSectionsHomotopyQh X)
    _ ((globalSectionsHomotopyQh X).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))) I
  rw [globalSectionsZeroHomologyUnit_app_quotient]
  infer_instance

/-- `H^0(X, -) ≅ Hom(𝒪_X[0], -)`, naturally on `D(𝒪_X)`. -/
def globalSectionsZeroHomologyIso : globalSectionsZeroHomology X ≅ unitDerivedHom X :=
  Functor.rightDerivedUnique _ _ (globalSectionsZeroHomologyUnit X) (unitDerivedHomUnit X)
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))

/-- `RΓ(X, -)` commutes with the shifts. -/
instance commShift_derivedModuleGlobalSectionsSmallEtaleAtModel :
    (derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift
    (derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2)
    ((globalSectionsHomotopyQh X).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) ℤ

/-- `Hom(𝒪_X[0], -)`, universe-lifted. -/
abbrev unitHomLifted :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤ AddCommGrpCat.{u + 1} :=
  preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor _ 0).obj
    (unitModuleSmallEtale X))) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u + 1}

/-- `H^0(X, -) ≅ Hom(𝒪_X[0], -)` without the shift by `0`. -/
def globalSectionsZeroHomologyIsoUnitHom : globalSectionsZeroHomology X ≅ unitHomLifted X :=
  globalSectionsZeroHomologyIso X ≪≫
    Functor.isoWhiskerRight (shiftFunctorZero (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) ℤ)
      (unitHomLifted X) ≪≫ Functor.leftUnitor _

end AlgebraicGeometry.Space
