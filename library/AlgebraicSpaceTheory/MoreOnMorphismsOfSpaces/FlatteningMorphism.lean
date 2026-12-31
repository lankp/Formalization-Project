/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatteningMorphismByBlowup.lean,
FlatteningFiniteTypeMorphismByBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.InvertibleModuleTriviality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartFactorizationEnoughObjects
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFinitePresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageBaseChangeAffineDerived
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealSheafSmulTop
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeAffineChartwise
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeEtaleSquare
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.OpenImmersionFppfLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.StrictTransformSpaceFlatEtaleDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.IdealPowerGradedFamily
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformAffinePushforward
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformStructureSheaf
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubschemeOfIdeal
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapSurjectivityLocus
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismsClosedSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismsModuleSupport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProperClosedSubspaceStage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProperMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedFinitePresentationEmbedding
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatteningBlowup
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedSubspaceStructureSheafFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafPushforwardDictionary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraSectionsCutoff
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealPowerTwist
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleOfUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpaceMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroComparison
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGenerators
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGrading
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.HomologicalAlgebra.CoherentTwoOutOfThree.Basic
public import Preliminaries.ModulesOnSites.Spaces.QuasicoherentDerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedRestrictScalarsComp
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.SchemeModulesSpelling.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import SchemeTheory.AlgebraicCurves.VanishingResults.GlobalSectionsGeneration
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.ClosedPoints
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.TautologicalTuple
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.AlternatingAffineIntersections
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.DegreeZero
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.CohomologyOfSchemes.MoreMorphisms.ThickeningMorphism.QuasiAffineAscent
public import SchemeTheory.CohomologyOfSchemes.Perfect.ProperFlatGlobalSections
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceTwist
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Global
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleDegreeZero
public import SchemeTheory.PropertiesOfSchemes.EnriquesSeveriZariski.Multiplication
public import SchemeTheory.TopologiesOnSchemes.Fppf.SliceFiniteProducts
public import SchemeTheory.TopologiesOnSchemes.FppfCompletedLocalRing
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# Flattening a morphism by blowing up

Let `f : X ⟶ A` be a morphism of algebraic spaces that is flat and locally of finite presentation
over an open subspace `U` of `A`. There is a blowup of `A` in a closed subspace that does not meet
`U` such that the strict transform of `X` is flat and of finite presentation.

## Main results

* `exists_isBlowupAlong_isFlat_isFinitePresentation_strictTransformSpaceToBlowUp`: the statement for
  `A` quasi-compact and quasi-separated, `U` quasi-compact and `f` of finite type and
  quasi-separated.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 087E
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Closed subspaces -/

section ClosedSubspace

variable {A Y : AlgebraicSpaces B S hS} (g : Y ⟶ A) (U : OpenSubspaces B S hS A.1)
  (W : ClosedSubspaces B S hS Y.1)

/-- The restriction of the structure sheaf of a closed subspace `W` of `Y` over an open subspace of
the base is the structure sheaf of the restriction of `W`. -/
private theorem nonempty_modulePullback_restrictOverι_pushforwardStructureSheaf_iso :
    Nonempty ((modulePullback B S hS (restrictOverι g U)).obj
        (pushforwardStructureSheaf B S hS Y W) ≅
      pushforwardStructureSheaf B S hS (restrictOver g U)
        (preimageClosedSubspace (restrictOverι g U) W)) := by
  let W' := preimageClosedSubspace (restrictOverι g U) W
  let gW : (⟨W'.1.toFunctor, W'.2.1⟩ : AlgebraicSpaces B S hS) ⟶ ⟨W.1.toFunctor, W.2.1⟩ :=
    ObjectProperty.homMk (W.1.fromPreimage (restrictOverι g U).hom)
  have sq : IsPullback gW (subspaceInclusion B S hS (restrictOver g U) W')
      (subspaceInclusion B S hS Y W) (restrictOverι g U) :=
    IsPullback.of_map (ObjectProperty.ι _)
      (ObjectProperty.hom_ext _ (Subfunctor.fromPreimage_ι W.1 (restrictOverι g U).hom))
      (Subfunctor.isPullback_preimage (restrictOverι g U).hom W.1)
  obtain ⟨q, hq, hq'⟩ := (isIso_moduleBaseChangeMap_app_of_isAffineHom sq
    (isAffineHom_of_isClosedImmersion B S hS _ W.2.2)
    (SheafOfModules.unit (structureRingSheaf B S hS ⟨W.1.toFunctor, W.2.1⟩))
    (SheafOfModules.isQuasicoherentOnSite_unit _)).out
  exact ⟨.trans ⟨_, q, hq, hq'⟩
    ((modulePushforward B S hS (subspaceInclusion B S hS (restrictOver g U) W')).mapIso
      (modulePullbackUnitIso B S hS gW))⟩

variable {g U W}

/-- The second projection of a fibre product is locally of finite presentation if the first
morphism is. -/
private theorem isLocallyOfFinitePresentation_snd_fiberProduct {C : AlgebraicSpaces B S hS}
    (c : C ⟶ A) (hg : IsLocallyOfFinitePresentation B S hS g.hom) :
    IsLocallyOfFinitePresentation B S hS (pullback.snd g.hom c.hom) :=
  (isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS g c) hg

/-- If the restriction of a closed subspace `W` over `U` is flat and locally of finite presentation
over `U`, then the restriction of the structure sheaf of `W` over `U` is of finite presentation and
flat over `U`. -/
private theorem isFinitePresentationOnSite_and_isFlatOver_pushforwardStructureSheaf
    (hg : IsLocallyOfFinitePresentation B S hS g.hom)
    (hWflat : IsFlat B S hS
      ((preimageClosedSubspace (restrictOverι g U) W).1.ι ≫ (restrictOverHom g U).hom))
    (hWfp : IsLocallyOfFinitePresentation B S hS
      ((preimageClosedSubspace (restrictOverι g U) W).1.ι ≫ (restrictOverHom g U).hom)) :
    ((modulePullback B S hS (restrictOverι g U)).obj
        (pushforwardStructureSheaf B S hS Y W)).IsFinitePresentationOnSite ∧
      IsFlatOver B S hS (restrictOver g U).2 (restrictOverHom g U).hom
        ((modulePullback B S hS (restrictOverι g U)).obj
          (pushforwardStructureSheaf B S hS Y W)) := by
  obtain ⟨e⟩ := nonempty_modulePullback_restrictOverι_pushforwardStructureSheaf_iso g U W
  set WU := preimageClosedSubspace (restrictOverι g U) W
  have hι : IsLocallyOfFinitePresentation B S hS WU.1.ι :=
    isLocallyOfFinitePresentation_of_comp B S hS WU.2.1 (restrictOver g U).2 U.2.1 _ _ hWfp
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
        (isLocallyOfFinitePresentation_snd_fiberProduct U.toSpaceι hg))
  have hker := (isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf B S hS
    (subspaceInclusion B S hS (restrictOver g U) WU) WU.2.2).1
    ((isFinitePresentation_iff_isLocallyOfFinitePresentation B S hS
      (subspaceInclusion B S hS (restrictOver g U) WU) WU.2.2).2 hι)
  rw [kernelIdealSheaf_eq_definingIdealSheaf] at hker
  exact ⟨.of_iso e.symm (isFinitePresentationOnSite_pushforwardStructureSheaf B S hS _ WU hker),
    .of_iso B S hS _ e.symm
      (isFlatOver_pushforwardStructureSheaf_of_isFlat B S hS WU (restrictOverHom g U) hWflat)⟩

/-- If the blowup in `Z` is a flattening blowup for the structure sheaf of a closed subspace `W` of
`Y`, then the strict transform of `W` is flat and locally of finite presentation. -/
private theorem IsFlatteningBlowup.isFlat_and_isLocallyOfFinitePresentation
    {A' : AlgebraicSpaces B S hS} {b : A' ⟶ A} {Z : ClosedSubspaces B S hS A.1}
    (h : IsFlatteningBlowup g (pushforwardStructureSheaf B S hS Y W) U Z b)
    (hg : IsLocallyOfFinitePresentation B S hS g.hom) :
    IsFlat B S hS (strictTransformSpaceToBlowUp B S hS
        (subspaceInclusion B S hS Y W ≫ g) b (Z.1.preimage b.hom)).hom ∧
      IsLocallyOfFinitePresentation B S hS (strictTransformSpaceToBlowUp B S hS
        (subspaceInclusion B S hS Y W ≫ g) b (Z.1.preimage b.hom)).hom := by
  obtain ⟨-, -, hb, hfp, hflat⟩ := h
  obtain ⟨-, e, -⟩ := exists_modulePushforward_strictTransformSheaf_iso B S hS
    (subspaceInclusion B S hS Y W) g b Z
    (SheafOfModules.unit (structureRingSheaf B S hS ⟨W.1.toFunctor, W.2.1⟩))
    (SheafOfModules.isQuasicoherentOnSite_unit _) hb
    (isAffineHom_of_isClosedImmersion B S hS _ W.2.2)
  obtain ⟨e₀⟩ := nonempty_strictTransformSheaf_unit_iso (subspaceInclusion B S hS Y W ≫ g) b hb
  set i' := strictTransformPullbackMap B S hS (subspaceInclusion B S hS Y W) g b with hi'
  set W' := strictTransform B S hS (subspaceInclusion B S hS Y W ≫ g) b (Z.1.preimage b.hom)
  have hk := isClosedImmersion_comp B S hS _ _ W'.2.2 (isClosedImmersion_of_isPullback B S hS
    (isPullback_strictTransformPullbackMap B S hS (subspaceInclusion B S hS Y W) g b) W.2.2)
  let eM := ((modulePushforwardCompIso B S hS (subspaceInclusion B S hS _ W') i').app
    (SheafOfModules.unit _)).symm ≪≫ (modulePushforward B S hS i').mapIso e₀.symm ≪≫ e
  have hkfp := isFinitePresentation_of_isFinitePresentationOnSite_structureSheafPushforward B S hS
    _ hk (.of_iso eM.symm hfp)
  have hkflat := isFlat_comp_of_isFlatOver_structureSheafPushforward B S hS _ hk
    (strictTransformPullbackToBlowUp B S hS g b) (.of_iso B S hS _ eM.symm hflat)
  have hkeq : (subspaceInclusion B S hS _ W' ≫ i') ≫ strictTransformPullbackToBlowUp B S hS g b =
      strictTransformSpaceToBlowUp B S hS (subspaceInclusion B S hS Y W ≫ g) b
        (Z.1.preimage b.hom) := by
    rw [Category.assoc, hi', strictTransformPullbackMap_toBlowUp]
  rw [← hkeq]
  exact ⟨hkflat, isLocallyOfFinitePresentation_comp B S hS W'.2.1
    (strictTransformPullback B S hS g b).2 A'.2 _ _ hkfp.1
    (isLocallyOfFinitePresentation_snd_fiberProduct b hg)⟩

/-- Let `W` be a closed subspace of an algebraic space `Y` of finite presentation over `A` such that
the restriction of `W` over `U` is flat and locally of finite presentation.  There is a blowup of
`A` in a closed subspace of finite presentation that does not meet `U` such that the strict
transform of `W` is flat and locally of finite presentation. -/
private theorem exists_isBlowupAlong_isFlat_strictTransformSpaceToBlowUp_of_closedSubspace
    (hg : IsFinitePresentation B S hS g.hom)
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (hWflat : IsFlat B S hS
      ((preimageClosedSubspace (restrictOverι g U) W).1.ι ≫ (restrictOverHom g U).hom))
    (hWfp : IsLocallyOfFinitePresentation B S hS
      ((preimageClosedSubspace (restrictOverι g U) W).1.ι ≫ (restrictOverHom g U).hom)) :
    ∃ (A' : AlgebraicSpaces B S hS) (b : A' ⟶ A) (Z : ClosedSubspaces B S hS A.1),
      IsFinitePresentation B S hS Z.1.ι ∧
        Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1) ∧
          IsBlowupAlong B S hS Z b ∧
            IsFlat B S hS (strictTransformSpaceToBlowUp B S hS
              (subspaceInclusion B S hS Y W ≫ g) b (Z.1.preimage b.hom)).hom ∧
              IsLocallyOfFinitePresentation B S hS (strictTransformSpaceToBlowUp B S hS
                (subspaceInclusion B S hS Y W ≫ g) b (Z.1.preimage b.hom)).hom := by
  have : Epi (C := Modules B S hS Y.1 Y.2) (structureProjection B S hS Y W) :=
    epi_structureProjection B S hS Y W
  obtain ⟨hfp, hflat⟩ :=
    isFinitePresentationOnSite_and_isFlatOver_pushforwardStructureSheaf hg.1 hWflat hWfp
  obtain ⟨Z, A', b, h⟩ := exists_isFlatteningBlowup hAqc hAqs U hUqc g
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS A.2 hAqc hg.2.1) hg.1
    (pushforwardStructureSheaf B S hS Y W)
    (isQuasicoherentOnSite_pushforwardStructureSheaf B S hS Y W)
    (isFiniteTypeOnSite_of_epi B S hS _ _ (structureProjection B S hS Y W)
      (isFiniteTypeOnSite_unit_structureRingSheaf B S hS Y)) hfp hflat
  exact ⟨A', b, Z, h.1, h.2.1, h.2.2.1, h.isFlat_and_isLocallyOfFinitePresentation hg.1⟩

end ClosedSubspace

/-! ### Morphisms of finite type -/

variable {A X : AlgebraicSpaces B S hS} {f : X ⟶ A}

/-- An algebraic space of finite type over a quasi-compact and quasi-separated base `A` has a
surjective étale morphism from a closed subspace of an algebraic space of finite presentation
over `A`. -/
private theorem exists_closedSubspace_isEtale_isSurjective
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1)
    (hf : IsFiniteType B S hS f.hom) :
    ∃ (Y : AlgebraicSpaces B S hS) (g : Y ⟶ A) (W : ClosedSubspaces B S hS Y.1)
      (u : (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X),
      IsFinitePresentation B S hS g.hom ∧ IsEtale B S hS u.hom ∧ IsSurjective B S hS u.hom ∧
        u ≫ f = subspaceInclusion B S hS Y W ≫ g := by
  obtain ⟨V, a, hVaff, has, hae⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1
      (isQuasiCompactSpace_source_of_isQuasiCompact B S hS A.2 hAqc hf.2)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := hVaff
  have hV : IsAlgebraicSpace B S hS (yoneda.obj V) := isAlgebraicSpace_yoneda B S hS V
  have haft : IsFiniteType B S hS (a ≫ f.hom) :=
    ⟨isLocallyOfFiniteType_comp B S hS hV X.2 A.2 a f.hom
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
        (isLocallyOfFinitePresentation_of_isEtale B S hS hae)) hf.1,
    isQuasiCompact_of_isQuasiCompactSpace B S hS A.2 hAqs
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS V hVaff) _⟩
  obtain ⟨Y, i, g, hY, hi, -, hg, hig⟩ :=
    exists_isClosedImmersion_isSeparated_isFinitePresentation_of_isFiniteType B S hS hV A.2
      (a ≫ f.hom) haft (isSeparated_of_scheme_isSeparated B S hS inferInstance _) hAqc hAqs
  have : Mono i := mono_of_isClosedImmersion B S hS i hi
  have he : inv (Subfunctor.toRange i) ≫ i = (Subfunctor.range i).ι := by
    rw [IsIso.inv_comp_eq, Subfunctor.toRange_ι]
  refine ⟨⟨Y, hY⟩, ObjectProperty.homMk g,
    ⟨Subfunctor.range i, isClosedSubspace_range_of_isClosedImmersion B S hS i hV hi⟩,
    ObjectProperty.homMk (inv (Subfunctor.toRange i) ≫ a), hg,
    isEtale_comp B S hS (isEtale_of_isIso B S hS _) hae,
    isSurjective_comp B S hS (isSurjective_of_isIso B S hS _)
      ((presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 V a).1 has),
    ObjectProperty.hom_ext _ ?_⟩
  change (inv (Subfunctor.toRange i) ≫ a) ≫ f.hom = (Subfunctor.range i).ι ≫ g
  rw [Category.assoc, ← hig, ← Category.assoc, he]

section RestrictOver

variable {Y : AlgebraicSpaces B S hS} {g : Y ⟶ A} (U : OpenSubspaces B S hS A.1)
  {W : ClosedSubspaces B S hS Y.1} {u : (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X}

/-- Let `W` be a closed subspace of `Y` over `A` and `u : W ⟶ X` an étale morphism over `A`.  Then
the restriction of `W` over `U` is étale over the restriction of `X` over `U`. -/
private theorem exists_isEtale_comp_pullback_snd (hu : IsEtale B S hS u.hom)
    (hw : u ≫ f = subspaceInclusion B S hS Y W ≫ g) :
    ∃ t : (W.1.preimage (restrictOverι g U).hom).toFunctor ⟶ pullback f.hom U.1.ι,
      IsEtale B S hS t ∧ t ≫ pullback.snd f.hom U.1.ι =
        (W.1.preimage (restrictOverι g U).hom).ι ≫ (restrictOverHom g U).hom := by
  have hw' : u.hom ≫ f.hom = W.1.ι ≫ g.hom := congrArg InducedCategory.Hom.hom hw
  have h := (Subfunctor.isPullback_preimage (restrictOverι g U).hom W.1).flip.paste_horiz
    (AlgebraicSpaces.isPullback_hom B S hS
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g U.toSpaceι)).flip
  rw [← hw'] at h
  have hc := (Category.assoc _ _ _).trans h.w.symm
  refine ⟨pullback.lift _ _ hc, isEtale_of_isPullback_of_isAlgebraicSpace B S hS
    (IsPullback.of_right (by rw [pullback.lift_snd]; exact h) (pullback.lift_fst _ _ hc)
      (IsPullback.of_hasPullback f.hom U.1.ι).flip)
    (preimageClosedSubspace (restrictOverι g U) W).2.1
    (isAlgebraicSpace_pullback B S hS f.hom U.1.ι X.2 U.2.1 A.2) W.2.1 X.2 hu,
    pullback.lift_snd _ _ hc⟩

/-- Let `W` be a closed subspace of `Y` over `A` and `u : W ⟶ X` an étale morphism over `A`.  If the
restriction of `X` over `U` is flat and locally of finite presentation, then so is that of `W`. -/
private theorem isFlat_and_isLocallyOfFinitePresentation_restrictOver (hu : IsEtale B S hS u.hom)
    (hw : u ≫ f = subspaceInclusion B S hS Y W ≫ g)
    (hflat : IsFlat B S hS (pullback.snd f.hom U.1.ι))
    (hfp : IsLocallyOfFinitePresentation B S hS (pullback.snd f.hom U.1.ι)) :
    IsFlat B S hS
        ((preimageClosedSubspace (restrictOverι g U) W).1.ι ≫ (restrictOverHom g U).hom) ∧
      IsLocallyOfFinitePresentation B S hS
        ((preimageClosedSubspace (restrictOverι g U) W).1.ι ≫ (restrictOverHom g U).hom) := by
  obtain ⟨t, ht, h⟩ := exists_isEtale_comp_pullback_snd U hu hw
  have hW := (preimageClosedSubspace (restrictOverι g U) W).2.1
  have hX := isAlgebraicSpace_pullback B S hS f.hom U.1.ι X.2 U.2.1 A.2
  exact ⟨h ▸ isFlat_comp B S hS hW hX U.2.1 _ _ (isFlat_of_isEtale B S hS ht) hflat,
    h ▸ isLocallyOfFinitePresentation_comp B S hS hW hX U.2.1 _ _
      (isLocallyOfFinitePresentation_of_isEtale B S hS ht) hfp⟩

end RestrictOver

/-- Let `f : X ⟶ A` be a morphism of finite type and quasi-separated, with `A` quasi-compact and
quasi-separated, that is flat and locally of finite presentation over a quasi-compact open subspace
`U` of `A`.  There is a blowup of `A` in a closed subspace of finite presentation that does not meet
`U` such that the strict transform of `X` is flat and of finite presentation. -/
@[stacks 087E]
theorem exists_isBlowupAlong_isFlat_isFinitePresentation_strictTransformSpaceToBlowUp
    (f : X ⟶ A) (U : OpenSubspaces B S hS A.1)
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (hft : IsFiniteType B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (hflat : IsFlat B S hS (pullback.snd f.hom U.1.ι))
    (hlfp : IsLocallyOfFinitePresentation B S hS (pullback.snd f.hom U.1.ι)) :
    ∃ (A' : AlgebraicSpaces B S hS) (b : A' ⟶ A) (Z : ClosedSubspaces B S hS A.1),
      IsFinitePresentation B S hS Z.1.ι ∧
        Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1) ∧
          IsBlowupAlong B S hS Z b ∧
            IsFlat B S hS (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom ∧
              IsFinitePresentation B S hS
                (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom := by
  obtain ⟨Y, g, W, u, hg, hu, hus, hw⟩ :=
    exists_closedSubspace_isEtale_isSurjective hAqc hAqs hft
  obtain ⟨hWflat, hWfp⟩ :=
    isFlat_and_isLocallyOfFinitePresentation_restrictOver U hu hw hflat hlfp
  obtain ⟨A', b, Z, hZfp, hUZ, hb, hW'flat, hW'fp⟩ :=
    exists_isBlowupAlong_isFlat_strictTransformSpaceToBlowUp_of_closedSubspace hg hAqc hAqs
      hUqc hWflat hWfp
  rw [← hw] at hW'flat hW'fp
  obtain ⟨hXflat, hXfp⟩ :=
    isFlat_and_isLocallyOfFinitePresentation_strictTransformSpaceToBlowUp_of_comp hb f u hu hus
      hW'flat hW'fp
  have hcl := strictTransformSubfunctor_isClosedSubspace B S hS f b (Z.1.preimage b.hom)
  have sq := AlgebraicSpaces.isPullback_hom B S hS
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)
  exact ⟨A', b, Z, hZfp, hUZ, hb, hXflat, hXfp,
    isQuasiCompact_comp B S hS (strictTransformPullback B S hS f b).2 A'.2 _ _
      (isQuasiCompact_of_isClosedImmersion' B S hS hcl.2)
      (isQuasiCompact_of_isPullback B S hS sq hft.2),
    isQuasiSeparated_comp B S hS hcl.1 (strictTransformPullback B S hS f b).2 _ _
      (isQuasiSeparated_of_isClosedImmersion B S hS hcl.2)
      (isQuasiSeparated_of_isPullback B S hS sq hqs)⟩

end AlgebraicGeometry.Space
