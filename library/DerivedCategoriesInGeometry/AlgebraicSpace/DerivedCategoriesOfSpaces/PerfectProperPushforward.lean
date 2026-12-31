/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectProperPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.PerfectMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentGenericFreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ChartSlicePerfectness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectPushforwardTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FppfDescent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperMorphismSupport

/-!
# The derived direct image of a perfect complex along a perfect proper morphism

Let `f : X ⟶ Y` be a perfect proper morphism to a Noetherian algebraic space and `E` a perfect
complex on `X`. That `Rf_* E` is perfect can be checked over the affine étale charts of `Y`. Over an
affine Noetherian scheme, `RΓ(Rf_* E)` has finite cohomology modules, since `f` is proper, and
finite Tor dimension, since `f` and `E` are perfect. So it is perfect.

## Main results

* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_of_isProper_of_isAffine`: the case of
  an affine target.
* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_of_isProper`: the theorem.

## References

* [Stacks Project, Tag 0E4U](https://stacks.math.columbia.edu/tag/0E4U)
* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 08GK](https://stacks.math.columbia.edu/tag/08GK)
* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

attribute [local instance] isGrothendieckAbelian_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- Over a Noetherian ring, a complex of finite Tor dimension with finite cohomology modules is
perfect. -/
theorem _root_.DCAG.Perfect.isPerfect_of_hasFiniteTorDimensionCanonical_of_moduleFinite
    {R : Type u} [CommRing R] [IsNoetherianRing R] (K : DerivedCategory (ModuleCat.{u} R))
    (hTor : DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R K)
    (hfin : ∀ i : ℤ,
      Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)) :
    DCAG.Perfect.IsPerfect K := by
  obtain ⟨a, b, hab⟩ :=
    (DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical
      _ K).1 hTor
  obtain ⟨Fl, hflat, hGE, hLE, ⟨eFl⟩⟩ :=
    (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ K a b).1 hab
  have hpc : DCAG.PseudoCoherence.IsPseudoCoherent K :=
    ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology K 0 R).2.1).2
      ⟨⟨b, fun i hi => IsZero.of_iso (DerivedCategory.isZero_of_isLE _ b i hi)
        ((DerivedCategory.homologyFunctor _ i).mapIso eFl)⟩, hfin⟩
  exact (DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension K).1.2
    ⟨hpc, a, b, Fl, hflat, hGE, hLE, ⟨eFl⟩⟩

/-- Let `f : X ⟶ Y` be proper. The support of a coherent module on `X` is proper over `Y`. -/
theorem hasProperSupport_of_isCoherent_of_isProper {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hflft : IsLocallyOfFiniteType B S hS f.hom) (hfProper : IsProper B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F) :
    HasProperSupport B S hS X.2 Y.2 f.hom hflft ((SheafOfModules.toSheaf _).obj F) := by
  have := hF.toIsCoherentOnSite
  have := isFiniteTypeOnSite_of_isCoherentOnSite B S hS X F
  exact hasProperSupport_toSheaf_of_isProper B S hS X.2 Y.2 f.hom hflft hfProper F

/-- Let `U` be an affine scheme of the site. The derived sections of a complex with coherent
cohomology sheaves have finite cohomology modules. -/
theorem moduleFinite_homology_representedAffineDerivedSections (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (K : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)))
    (hKq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ K)
    (hK : ∀ i : ℤ, IsCoherent B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      ((DerivedCategory.homologyFunctor _ i).obj K)) (i : ℤ) :
    Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
        i).obj ((representedAffineDerivedSections B S hS U).obj K)) := by
  have := moduleFinite_representedAffineSections B S hS U _ (hKq i)
    (representedAffineFinalChart B S hS U)
    (isTerminalChartOfIso (B := B) (S := S) (hS := hS) U (Iso.refl _))
    (isAffineChart_representedAffineFinalChart B S hS U)
    (moduleFinite_sections_of_isCoherent B S hS _ _ _ (hK i)
      (isAffineChart_representedAffineFinalChart B S hS U))
  exact Module.Finite.equiv
    (representedAffineDerivedSectionsHomologyIso B S hS U K hKq i).symm.toLinearEquiv

/-- Let `f : X ⟶ U` be a perfect morphism from a quasi-compact quasi-separated algebraic space to an
affine scheme, and `E` perfect on `X`. The derived sections of `Rf_* E` have finite Tor dimension.
-/
theorem hasFiniteTorDimensionCanonical_representedAffineDerivedSections_of_isPerfect
    (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    (hfPerfect : IsPerfect B S hS f.hom) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) :
    letI := modulePushforward_additive B S hS f
    DCAG.TorAmplitude.HasFiniteTorDimensionCanonical
      Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((representedAffineDerivedSections B S hS U).obj
        ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E)) := by
  let := modulePushforward_additive B S hS f
  obtain ⟨I, hI, ⟨eI⟩⟩ := exists_isKInjective_iso_modules B S hS E
  obtain ⟨e'⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS f
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    (Functor.totalRightDerivedUnit _ _ _) I hI
  exact DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso
    ((representedAffineDerivedSections B S hS U).mapIso
      (e'.symm ≪≫ (DCAG.DerivedFunctor.totalRightDerived
        (modulePushforward B S hS f)).mapIso eI.symm))
    (preservesFiniteTorDimensionSections_of_isPerfect B S hS U f hfPerfect hXqc hXqs I hI
      (RingedSite.IsPerfect.of_iso _ hE eI))

/-- A perfect complex on a Noetherian algebraic space is bounded with coherent cohomology. -/
theorem derivedCategoryBBounded_isCoherent_of_isPerfect
    {X : AlgebraicSpaces B S hS} (hXN : IsNoetherian B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) :
    DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2) E := by
  obtain ⟨a', b', hbd⟩ := exists_isZero_homology_of_isPerfect B S hS X hXN.1 E hE
  exact ⟨⟨⟨a', fun n hn => hbd n (Or.inl hn)⟩, ⟨b', fun n hn => hbd n (Or.inr hn)⟩⟩, fun i =>
    { toIsQuasicoherentOnSite := qcohDerived_of_isPerfect B S hS X E hE i
      toIsCoherentOnSite := isCoherentOnSite_homology_of_isPseudoCoherent_of_isNoetherian
        B S hS X.1 X.2 hXN E (RingedSite.isPseudoCoherent_of_isPerfect_general _ hE) i }⟩

/-- Let `f : X ⟶ U` be a perfect proper morphism to an affine locally Noetherian scheme and `E` a
perfect complex on `X`. Then `Rf_* E` is perfect. -/
theorem isPerfect_derivedModulePushforward_of_isProper_of_isAffine (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hU : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U))
    {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    (hfPerfect : IsPerfect B S hS f.hom) (hfProper : IsProper B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) :
    letI := modulePushforward_additive B S hS f
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).IsPerfect
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) := by
  let := modulePushforward_additive B S hS f
  let Y : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have hYN : IsNoetherian B S hS Y.1 :=
    ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS U inferInstance,
      IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
        (isAffineSpace_yoneda B S hS U inferInstance),
      hasEtaleLocalProperty_of_representable B S hS _ _ U (Iso.refl _) hU⟩
  have hXN : IsNoetherian B S hS X.1 :=
    isNoetherian_of_isProper_toAffine B S hS U inferInstance f hfProper
  have hflft : IsLocallyOfFiniteType B S hS f.hom := hfProper.2.1.1
  set K := (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E
  have hKq : QcohDerived B S hS Y K :=
    qcohDerived_rightDerived_obj B S hS f hfProper.2.1.2
      (isQuasiSeparated_of_isSeparated B S hS hfProper.1) _
      (Functor.totalRightDerivedUnit _ _ _) E (qcohDerived_of_isPerfect B S hS X E hE)
  have hEb := derivedCategoryBBounded_isCoherent_of_isPerfect B S hS hXN E hE
  have hKb := derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport B S hS f
    hflft hYN E hEb fun i =>
      hasProperSupport_of_isCoherent_of_isProper B S hS f hflft hfProper _ (hEb.2 i)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U K hKq
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_representedAffineDerivedAssociated_obj B S hS U _
      (DCAG.Perfect.isPerfect_of_hasFiniteTorDimensionCanonical_of_moduleFinite _
        (hasFiniteTorDimensionCanonical_representedAffineDerivedSections_of_isPerfect
          B S hS U f hfPerfect hXN.1 hXN.2.1 E hE)
        (moduleFinite_homology_representedAffineDerivedSections B S hS U K hKq hKb.2)))
    (asIso ((representedAffineDerivedAdjunction B S hS U).counit.app K))

/-- Let `X' = Y' ×_Y X` for a morphism `f : X ⟶ Y` and an étale morphism `c : Y' ⟶ Y`, with
projection `g : X' ⟶ Y'`. The restriction of `Rf_* E` to `Y'` is `Rg_*` of the restriction of `E` to
`X'`. -/
private theorem nonempty_derivedPushforward_etaleModulePullback_iso
    {X Y X' Y' : AlgebraicSpaces B S hS} {i : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {c : Y' ⟶ Y}
    (sq : IsPullback i g f c) (hi : IsEtale B S hS i.hom) (hc : IsEtale B S hS c.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    Nonempty ((etaleModulePullback.{u, u} B S hS c hc).mapDerivedCategory.obj
        ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) ≅
      (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS g)).obj
        ((etaleModulePullback.{u, u} B S hS i hi).mapDerivedCategory.obj E)) := by
  let Pc := etaleModulePullback.{u, u} B S hS c hc
  let Pi := etaleModulePullback.{u, u} B S hS i hi
  have hRc := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))
    Pc.mapDerivedCategory Pc.mapDerivedCategoryFactorsh
  have hRi := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))
    Pi.mapDerivedCategory Pi.mapDerivedCategoryFactorsh
  exact ⟨(derivedModulePushforwardEtaleRestrictIso B S hS sq hc
    (etaleModuleLowerShriekAdjunction B S hS i hi)
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS g))
    Pi.mapDerivedCategory Pc.mapDerivedCategory
    (Functor.totalRightDerivedUnit _ _ _) (Functor.totalRightDerivedUnit _ _ _)
    Pi.mapDerivedCategoryFactorsh.inv Pc.mapDerivedCategoryFactorsh.inv).app E⟩

/-- Let `f : X ⟶ Y` be a perfect proper morphism to a Noetherian algebraic space and `E` a perfect
complex on `X`. Then `Rf_* E` is perfect. -/
@[stacks 0E4U]
theorem isPerfect_derivedModulePushforward_of_isProper {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hY : IsNoetherian B S hS Y.1) (hfPerfect : IsPerfect B S hS f.hom)
    (hfProper : IsProper B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) := by
  refine isPerfect_of_forall_isAffineChart B S hS Y _ fun V hV => ?_
  let i := chartBaseChangeInclusion B S hS f V
  let g : chartBaseChangeSpace B S hS f V ⟶ chartSpace B S hS Y V :=
    chartBaseChangeProjection B S hS f V
  have sq : IsPullback i g f (chartToSpace B S hS Y V) :=
    isPullback_chartBaseChangeInclusion B S hS f V
  have hc : IsEtale B S hS (chartToSpace B S hS Y V).hom := isEtale_chartToSpace B S hS Y V
  have hi : IsEtale B S hS i.hom := isEtale_chartBaseChangeInclusion B S hS f V
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) := hV
  have hg := isPerfect_derivedModulePushforward_of_isProper_of_isAffine B S hS
    ((SmallEtale.toOver B S hS Y.1).obj V) (isLocallyNoetherian_chartScheme B S hS Y hY.2.2 V) g
    (isPerfect_of_isPullback_of_isFlat B S hS sq (isFlat_of_isEtale B S hS hc) hfPerfect)
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hfProper) _
    (isPerfect_etaleModulePullback B S hS X i hi E hE)
  obtain ⟨e⟩ := nonempty_derivedPushforward_etaleModulePullback_iso B S hS sq hi hc E
  refine RingedSite.IsPerfect.of_iso _ hg ?_
  exact e.symm ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (etaleModulePullbackChartToSpaceNatIso B S hS Y V)).app _ ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).app _

end AlgebraicGeometry.Space
