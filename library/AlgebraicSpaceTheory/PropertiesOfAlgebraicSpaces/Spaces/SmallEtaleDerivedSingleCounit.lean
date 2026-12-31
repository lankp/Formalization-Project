/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedSingleCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.CohomologyBaseChangeChartReduction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocalHigher
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.CompactGeneration.SquareQcqs
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ProperSupport
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeStalks
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafDirectImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DefiningIdealSheafKernel
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GeometricEvaluationRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TorIndependenceChartModels
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.InverseSystemSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PerfectnessLocalOnSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChangeEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangePasting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedIsoLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Preliminaries.Categories.Adjunction.BaseChangeSquareTransport
public import Preliminaries.Categories.Adjunction.KunnethBaseChange
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapSndBaseChange
public import Preliminaries.Categories.Adjunction.TransportedTensorHomAdjunction
public import Preliminaries.Categories.Monoidal.RigidLift
public import Preliminaries.CohomologyOfSheaves.CechSpectralSequence.SequenceAndSecondPage
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackLocality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictFunctorInjectives
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedBoundedAboveLocal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomothetyOfUnitHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.PowerTorsionRestriction
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.DerivedTensorDatumBridge
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral
public import Preliminaries.CohomologyOnSites.DerivedTensor.SheafTensorColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLawNaturality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryBounds
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOverAnObjectNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedBiduality
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsOfASpace
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedRestrictionMonoidal
public import Preliminaries.CohomologyOnSites.Perfect.DistinguishedTrianglesGeneral
public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongAnEquivalence
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceGeneral
public import Preliminaries.CohomologyOnSites.Perfect.RestrictionGeneral
public import Preliminaries.CohomologyOnSites.Perfect.SiteEquivalenceTransport
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CoherentModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CohomologyBoundedAbove
public import Preliminaries.ModulesOnSites.Sheaf.ZeroLocality
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Ext.DerivedFiniteness
public import Preliminaries.DerivedCategories.BaseChangePathComparison
public import Preliminaries.DerivedCategories.ConeOfScalar
public import Preliminaries.DerivedCategories.ConeOfZero
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyFactorsh
public import Preliminaries.DerivedCategories.ExcisionGluing
public import Preliminaries.DerivedCategories.HomBicomplexExt
public import Preliminaries.DerivedCategories.Koszul.AlternatingCechFunctor
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.DerivedCategories.LocallySmallRoof
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtendScalarsAlongSurjection
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sheaf.TerminalObjectFreeResolution
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleProjectiveDetection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.KInjectiveProducts
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatExactPairing
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Composite
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.SingleDegreeUnit
public import Preliminaries.MoreOnAlgebra.Devissage.CompactGeneratedNatTransLocallySmall
public import Preliminaries.MoreOnAlgebra.Devissage.IsoLocusOfNatTrans
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
public import Preliminaries.MoreOnAlgebra.Homology.Koszul.ContragredientComplex
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteFlatCoverDescent
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceDescent
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceTransitivity
public import Preliminaries.MoreOnAlgebra.TorIndependence
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.Topology.Noetherian.Image
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AlternatingAffineIntersections
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFinitePresentation
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSliceFiniteType
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleCohomology.WeightedTrace.WeightedTraceDerived
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceTensor

/-!
# The derived counit at a direct image in degree zero (Stacks 0FPI)

For a morphism `f : X ⟶ Y` of algebraic spaces and an `𝒪_X`-module `H`, the map
`Lf^*((f_*H)[0]) ⟶ Lf^*Rf_*(H[0]) ⟶ H[0]` factors through the comparison `Lf^* ⟶ f^*` on the
homotopy category, followed by the counit `f^*f_* ⟶ id` in degree zero.

## Main results

* `DCAG.DerivedSingleCounit.single_counit`: the identification of the composite
  `L((F H)[0]) ⟶ (mp F H)[0] ⟶ H[0]`, for exact functors, adjunctions `P ⊣ F` and `mp ⊣ w` with
  `F = w`, and a comparison `Qh ⋙ L ⟶ P ⋙ Qh`.
* `CategoryTheory.Adjunction.map_comp_map_comp_counit`: for an adjunction `L ⊣ R`, the image under
  `L` of a composite with a morphism `R(d)`, followed by the counit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy
  sourceQuasiIso pullbackMapHomotopy pushforwardMapHomotopy pullbackAdjPushforwardMapHomotopy)

universe u

/-! ### The counit of an adjunction in degree zero -/

namespace DCAG.DerivedSingleCounit

variable {A Bc : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category Bc] [Abelian Bc] [HasDerivedCategory Bc]

omit [HasDerivedCategory A] [HasDerivedCategory Bc] in
/-- Degreewise: `P(s) ≫ ε_T = pm ≫ (single-map iso) ≫ ε_M` on the complex `(F H)[0]`. -/
theorem complex_counit (F : A ⥤ Bc) [F.Additive] (P mp : Bc ⥤ A) [P.Additive] [mp.Additive]
    (adjT : P ⊣ F) (adjM : mp ⊣ F) (H : A) :
    (P.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app H) ≫
      (NatTrans.mapHomologicalComplex adjT.counit (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj H) =
    (NatIso.mapHomologicalComplex (adjT.leftAdjointUniq adjM) (ComplexShape.up ℤ)).hom.app
        ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj (F.obj H)) ≫
      (HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).hom.app (F.obj H) ≫
        (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map (adjM.counit.app H) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp only [Functor.comp_obj, Functor.mapHomologicalComplex_obj_X, Functor.id_obj,
      HomologicalComplex.singleMapHomologicalComplex, NatIso.ofComponents_inv_app,
      HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, ↓reduceDIte,
      NatTrans.mapHomologicalComplex_app_f, NatIso.ofComponents_hom_app,
      NatIso.mapHomologicalComplex_hom_app_f, HomologicalComplex.single_map_f_self]
    rw [← Adjunction.leftAdjointUniq_hom_app_counit adjT adjM, ← Category.assoc,
      (adjT.leftAdjointUniq adjM).hom.naturality, Category.assoc]
    congr 1
    have aux : ∀ (Z : A) (_ : Z = H) (D₀ : A) (p : D₀ = mp.obj (F.obj Z))
        (q : D₀ = mp.obj (F.obj H)) (r : H = Z),
        eqToHom p ≫ adjM.counit.app Z = eqToHom q ≫ adjM.counit.app H ≫ eqToHom r := by
      rintro Z rfl D₀ rfl q r
      simp
    rw [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXSelf,
      HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom,
      eqToIso.inv, eqToHom_map, eqToHom_trans_assoc]
    refine aux _ ?_ _ _ _ _
    simp
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

omit [HasDerivedCategory A] in
/-- The inverse of `mapSingleQhIso` at `H`. -/
theorem mapSingleQhIso_inv_app (w : A ⥤ Bc) [w.Additive] (H : A) :
    (DCAG.DerivedFunctor.mapSingleQhIso w 0).inv.app H =
      (DerivedCategory.quotientCompQhIso Bc).inv.app
          ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj (w.obj H)) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex w (ComplexShape.up ℤ) 0).inv.app
            H)) := by
  simp only [Functor.comp_obj, DerivedFunctor.mapSingleQhIso, Functor.isoWhiskerLeft_trans,
    Iso.trans_inv, Functor.isoWhiskerLeft_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Category.assoc, NatTrans.comp_app, Functor.whiskerLeft_app,
    DerivedIndexing.singleFunctorIsoCompQh_hom_app, Functor.whiskerRight_app,
    HomotopyCategory.quotient_obj_singleFunctors_obj,
    DerivedIndexing.singleFunctorPostcompQuotientIso_hom_app, CategoryTheory.Functor.map_id,
    Functor.comp_map, DerivedIndexing.mapHomotopyCategoryFactors_inv_app,
    DerivedIndexing.singleFunctorPostcompQuotientIso_inv_app, Category.comp_id,
    DerivedCategory.Q_obj_single_obj]
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans ((congrArg (_ ≫ ·)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))

/-- The inverse of `singleFunctorIsoCompQh` at `H`. -/
theorem singleFunctorIsoCompQh_inv_app (H : A) :
    (DerivedCategory.singleFunctorIsoCompQh A 0).inv.app H =
      (DerivedCategory.quotientCompQhIso A).hom.app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj H) := by
  have h := DCAG.DerivedIndexing.singleFunctorIsoCompQh_hom_app (C := A) 0 H
  exact Iso.inv_ext (f := (DerivedCategory.singleFunctorIsoCompQh A 0).app H)
    ((congrArg (· ≫ _) h).trans ((DerivedCategory.quotientCompQhIso A).inv_hom_id_app _))

/-- For morphisms of complexes with `g₁ ≫ g₂ = m₁ ≫ m₂ ≫ m₃`, the comparison `quotient ⋙ Qh ≅ Q`
carries the images of `g₁` and `g₂` to those of `m₁`, `m₂` and `m₃`. -/
theorem map_comp_map_comp_quotientCompQhIso_hom_app {X Y Z X₁ X₂ : CochainComplex A ℤ}
    (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z)
    (m₁ : X ⟶ X₁) (m₂ : X₁ ⟶ X₂) (m₃ : X₂ ⟶ Z) (h : g₁ ≫ g₂ = m₁ ≫ m₂ ≫ m₃) :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map g₁ ≫
        (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map g₂ ≫
        (DerivedCategory.quotientCompQhIso A).hom.app Z =
      (DerivedCategory.quotientCompQhIso A).hom.app X ≫ DerivedCategory.Q.map m₁ ≫
        DerivedCategory.Q.map m₂ ≫ DerivedCategory.Q.map m₃ := by
  rw [← Functor.map_comp_assoc, (DerivedCategory.quotientCompQhIso A).hom.naturality, h]
  simp

/-- If `L(θ) ≫ c₂ = c₁ ≫ θ'` and `θ' ≫ ε ≫ t = k ≫ m₁ ≫ m₂ ≫ m₃`, then
`L(a ≫ θ) ≫ c₂ ≫ ε ≫ t = L(a) ≫ c₁ ≫ k ≫ m₁ ≫ m₂ ≫ m₃`, up to identities. -/
private theorem map_comp_comp_eq_of_comm {D₁ D₂ : Type*} [Category D₁] [Category D₂] (L : D₁ ⥤ D₂)
    {X₀ X₁ X₂ : D₁} (a : X₀ ⟶ X₁) (θ : X₁ ⟶ X₂) {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ : D₂}
    (c₂ : L.obj X₂ ⟶ Y₂) (ε : Y₂ ⟶ Y₃) (t : Y₃ ⟶ Y₇) (c₁ : L.obj X₁ ⟶ Y₁) (θ' : Y₁ ⟶ Y₂)
    (k : Y₁ ⟶ Y₄) (m₁ : Y₄ ⟶ Y₅) (m₂ : Y₅ ⟶ Y₆) (j : Y₆ ⟶ Y₆) (m₃ : Y₆ ⟶ Y₇)
    (hj : j = 𝟙 _) (hn : L.map θ ≫ c₂ = c₁ ≫ θ') (hD : θ' ≫ ε ≫ t = k ≫ m₁ ≫ m₂ ≫ m₃) :
    L.map ((a ≫ θ) ≫ 𝟙 X₂) ≫ c₂ ≫ ε ≫ t =
      L.map (𝟙 X₀) ≫ (L.map a ≫ c₁ ≫ k ≫ m₁) ≫ m₂ ≫ j ≫ m₃ := by
  subst hj
  simp only [Category.comp_id, Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.assoc]
  rw [reassoc_of% hn, hD]

/-- Let `P ⊣ F` and `mp ⊣ w` be adjunctions with `F = w` and `Qh ⋙ L ⟶ P ⋙ Qh` a comparison of the
functors on homotopy categories. The comparison `L((F H)[0]) ⟶ (mp F H)[0]` followed by the counit
of `mp ⊣ w` in degree `0` is the comparison at `(F H)[0]` followed by the counit of `P ⊣ F` (Stacks
0FPI). -/
theorem single_counit (F w : A ⥤ Bc) [F.Additive] [w.Additive] (hF : F = w) (P mp : Bc ⥤ A)
    [P.Additive] [mp.Additive] (adjT : P ⊣ F) (adjM : mp ⊣ w)
    (L : DerivedCategory Bc ⥤ DerivedCategory A)
    (cmp : DerivedCategory.Qh ⋙ L ⟶ P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (E : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh =
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) (H : A) :
    L.map ((DCAG.DerivedFunctor.mapSingleQhIso w 0).inv.app H ≫
        (eqToHom E).app ((HomotopyCategory.singleFunctor A 0).obj H)) ≫
      cmp.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.singleFunctor A 0).obj H)) ≫
      DerivedCategory.Qh.map ((adjT.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).counit.app
        ((HomotopyCategory.singleFunctor A 0).obj H)) ≫
      (DerivedCategory.singleFunctorIsoCompQh A 0).inv.app H =
    L.map ((DerivedCategory.singleFunctorIsoCompQ Bc 0).hom.app (w.obj H)) ≫
      (L.map ((DerivedCategory.quotientCompQhIso Bc).inv.app
          ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj (w.obj H))) ≫
        cmp.app ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj (w.obj H))) ≫
        (DerivedCategory.quotientCompQhIso A).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj (w.obj H))) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (adjT.leftAdjointUniq (adjM.ofNatIsoRight (eqToIso hF).symm)) (ComplexShape.up ℤ)).hom.app
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj (w.obj H)))) ≫
      DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).hom.app
        (w.obj H)) ≫
      (DerivedCategory.singleFunctorIsoCompQ A 0).inv.app (mp.obj (w.obj H)) ≫
      (DerivedCategory.singleFunctor A 0).map (adjM.counit.app H) := by
  subst hF
  have hadj : adjM.ofNatIsoRight (eqToIso rfl).symm = adjM := by
    ext X
    simp [Adjunction.ofNatIsoRight]
  rw [hadj]
  simp only [eqToHom_refl, NatTrans.id_app]
  rw [mapSingleQhIso_inv_app, singleFunctorIsoCompQh_inv_app]
  refine map_comp_comp_eq_of_comm L _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (cmp.naturality ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).map
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app H))) ?_
  exact map_comp_map_comp_quotientCompQhIso_hom_app _ _ _ _ _ (complex_counit F P mp adjT adjM H)

end DCAG.DerivedSingleCounit

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard SheafOfModules.instAbelian

/-- Moving `R(d)` past the counit of `L ⊣ R`: if `L(b) ≫ ε = r₁ ≫ r₂` then
`L(a ≫ (e ≫ b) ≫ R(d)) ≫ ε = L(a ≫ e) ≫ r₁ ≫ r₂ ≫ d`, by naturality of the counit. -/
theorem _root_.CategoryTheory.Adjunction.map_comp_map_comp_counit {C D : Type*} [Category* C]
    [Category* D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) {A A' A'' : D} {Y₀ Y₁ : C}
    (a : A ⟶ A') (e : A' ⟶ A'') (b : A'' ⟶ R.obj Y₀) (d : Y₀ ⟶ Y₁) {Z : C}
    {r₁ : L.obj A'' ⟶ Z} {r₂ : Z ⟶ Y₀} (h : L.map b ≫ adj.counit.app Y₀ = r₁ ≫ r₂) :
    L.map (a ≫ (e ≫ b) ≫ R.map d) ≫ adj.counit.app Y₁ = L.map (a ≫ e) ≫ r₁ ≫ r₂ ≫ d := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.comp_map, adj.counit.naturality, ← Category.assoc (L.map b), h]
  simp only [Category.assoc, Functor.id_map]

end AlgebraicGeometry.Space
