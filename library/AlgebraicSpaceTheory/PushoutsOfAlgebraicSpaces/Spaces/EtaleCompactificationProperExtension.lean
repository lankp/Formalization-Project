/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleCompactificationProperExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldPointGaloisDescent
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
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.IdealPowerGradedFamily
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkInSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartwiseVanishing
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapSurjectivityLocus
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitContainment
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismsClosedSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismsModuleSupport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProperClosedSubspaceStage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProperMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedFinitePresentationEmbedding
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenImmersionAfterBlowup
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImagePartialSection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraSectionsCutoff
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealPowerTwist
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSmulOfAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointOfFieldValuedPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleOfUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpaceMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictTransformIsoNearClosure
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroComparison
public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGenerators
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGrading
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.HomologicalAlgebra.CoherentTwoOutOfThree.Basic
public import Preliminaries.ModulesOnSites.Spaces.QuasicoherentDerivedTensor
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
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
public import SchemeTheory.MoreOnFlatness.Flattening.VanishingAfterBaseChange
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleDegreeZero
public import SchemeTheory.PropertiesOfSchemes.EnriquesSeveriZariski.Multiplication
public import SchemeTheory.TopologiesOnSchemes.Fppf.SliceFiniteProducts
public import SchemeTheory.TopologiesOnSchemes.FppfCompletedLocalRing
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# Proper extensions of a morphism after an admissible blowup of a compactification

Let `T` be a quasi-compact and quasi-separated algebraic space over `S`, `U` separated and of finite
type over `T`, `f : V ⟶ U` a morphism, and `j : V ⟶ Y` a quasi-compact open immersion over `T` into
an algebraic space proper over `T`.

## Main results

* `AlgebraicGeometry.Space.exists_lift_range_eq_preimage_of_isBlowupAlong`: a morphism which misses
  the center lifts to a blowup
* `AlgebraicGeometry.Space.exists_isAdmissibleBlowup_isProper_extension`: there are a `V`-admissible
  blowup `Y' ⟶ Y` and an open subspace `V'` of `Y'` which contains `V`, such that `f` extends to a
  proper morphism `V' ⟶ U`

## References

* [Stacks Project, Tag 0F4A](https://stacks.math.columbia.edu/tag/0F4A)
* [Stacks Project, Tag 087F](https://stacks.math.columbia.edu/tag/087F)
* [Stacks Project, Tag 0F49](https://stacks.math.columbia.edu/tag/0F49)
* [Stacks Project, Tag 0CP3](https://stacks.math.columbia.edu/tag/0CP3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `b : Y' ⟶ Y` be the blowup of `Y` in a closed subspace `Zc` and `j : V ⟶ Y` a morphism whose
image does not meet `Zc`.  Then `j` lifts to `Y'`, and the image of the lift is the preimage of the
image of `j`. -/
theorem exists_lift_range_eq_preimage_of_isBlowupAlong {Y Y' : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    {Zc : ClosedSubspaces B S hS Y.1} {b : Y' ⟶ Y} (hbl : IsBlowupAlong B S hS Zc b)
    (j : V ⟶ Y.1)
    (hdisj : Disjoint (subspacePointSet B S hS Y.1 (Subfunctor.range j))
      (subspacePointSet B S hS Y.1 Zc.1)) :
    ∃ jl : V ⟶ Y'.1, jl ≫ b.hom = j ∧
      Subfunctor.range jl = (Subfunctor.range j).preimage b.hom := by
  set O := openComplementOfClosedSubspace B S hS Y Zc
  have hiso := isIso_fromPreimage_openComplement hbl
  obtain ⟨k, hk⟩ := (factorsThrough_openSubspace_iff_points B S hS Y.2 hV O.1 O.2 j).2 (by
    rintro _ ⟨v, rfl⟩
    have hmem : pointsMap B S hS V j v ∈ subspacePointSet B S hS Y.1 (Subfunctor.range j) :=
      ⟨pointsMap B S hS V (Subfunctor.toRange j) v, by
        rw [← pointsMap_comp_apply, Subfunctor.toRange_ι]⟩
    change _ ∈ subspacePointSet B S hS Y.1 O.1
    rw [subspacePointSet_openComplement]
    exact fun h ↦ Set.disjoint_left.1 hdisj hmem h)
  set jl : V ⟶ Y'.1 := k ≫ inv (O.1.fromPreimage b.hom) ≫ (O.1.preimage b.hom).ι with hjl
  have hjlb : jl ≫ b.hom = j := by
    rw [hjl, Category.assoc, Category.assoc, ← Subfunctor.fromPreimage_ι, IsIso.inv_hom_id_assoc,
      hk]
  refine ⟨jl, hjlb, le_antisymm ?_ ?_⟩
  · rintro W _ ⟨v, rfl⟩
    exact ⟨v, (CategoryTheory.congr_fun (NatTrans.congr_app hjlb W) v).symm⟩
  · rintro W y ⟨v, hv⟩
    have hyO : b.hom.app W y ∈ O.1.obj W := by
      rw [← hv, ← CategoryTheory.congr_fun (NatTrans.congr_app hk W) v]
      exact (k.app W v).2
    have hy : b.hom.app W (jl.app W v) = b.hom.app W y :=
      (CategoryTheory.congr_fun (NatTrans.congr_app hjlb W) v).trans hv
    have hinj : Function.Injective ((O.1.fromPreimage b.hom).app W) :=
      ((isIso_iff_bijective _).1 inferInstance).1
    exact ⟨v, congrArg Subtype.val
      (@hinj ⟨jl.app W v, (congrArg (· ∈ O.1.obj W) hy).mpr hyO⟩ ⟨y, hyO⟩ (Subtype.ext hy))⟩

/-- Let `r : P ⟶ Y` be separated and `γ : V ⟶ P` a morphism whose composite with `r` is a
quasi-compact open immersion `j`.  Then the scheme-theoretic image of `γ` is isomorphic to `Y` over
the image of `j`. -/
private theorem isIso_pullback_snd_schemeTheoreticImage_comp
    {V P Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hY : IsAlgebraicSpace B S hS Y) {j : V ⟶ Y} [Mono j]
    (hj : IsOpenSubspace B S hS (Subfunctor.range j))
    (hjqc : IsQuasiCompact B S hS (Subfunctor.range j).ι) {r : P ⟶ Y} (hr : IsSeparated B S hS r)
    {γ : V ⟶ P} (hγ : γ ≫ r = j) :
    IsIso (pullback.snd ((schemeTheoreticImageSubfunctor B S hS γ).ι ≫ r)
      (Subfunctor.range j).ι) := by
  have hs : (inv (Subfunctor.toRange j) ≫ γ) ≫ r = (Subfunctor.range j).ι := by
    rw [Category.assoc, hγ]
    exact (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι j).symm
  have hsγ : Subfunctor.range (inv (Subfunctor.toRange j) ≫ γ) = Subfunctor.range γ := by
    refine le_antisymm (Subfunctor.range_comp_le _ _) ?_
    have h := Subfunctor.range_comp_le (Subfunctor.toRange j) (inv (Subfunctor.toRange j) ≫ γ)
    rwa [IsIso.hom_inv_id_assoc] at h
  have h := isIso_pullback_snd_schemeTheoreticImageSubfunctor_comp_of_section B S hS hP hY r hr _ hj
    hjqc _ hs
  rwa [show schemeTheoreticImageSubfunctor B S hS (inv (Subfunctor.toRange j) ≫ γ) =
    schemeTheoreticImageSubfunctor B S hS γ by
      simp only [schemeTheoreticImageSubfunctor, hsγ]] at h

/-- Let `p : Y ⟶ T` be proper, `g : U ⟶ T` separated and of finite type, and `γ : V ⟶ Y ×_T U` a
morphism whose composite to `Y` is a quasi-compact open immersion `j`.  There is a blowup of `Y` in
a closed subspace of finite presentation off the image of `j`, such that the strict transform of the
scheme-theoretic image of `γ` is open in the blowup. -/
private theorem exists_isBlowupAlong_isOpenImmersion_of_isOpenImmersion
    {T U V Y : AlgebraicSpaces B S hS}
    (hTqc : IsQuasiCompactSpace B S hS T.1) (hTqs : IsAbsolutelyQuasiSeparated B S hS T.1)
    {g : U ⟶ T} (hgft : IsFiniteType B S hS g.hom) (hgsep : IsSeparated B S hS g.hom) {p : Y ⟶ T}
    (hp : IsProper B S hS p.hom) {j : V.1 ⟶ Y.1} (hj : IsOpenImmersion B S hS j)
    (hjqc : IsQuasiCompact B S hS j) {γ : V ⟶ AlgebraicSpaces.fiberProduct B S hS p g}
    (hγ : γ.hom ≫ (fiberProductFirst B S hS p g).hom = j) :
    ∃ (Y' : AlgebraicSpaces B S hS) (b : Y' ⟶ Y) (Zc : ClosedSubspaces B S hS Y.1),
      IsFinitePresentation B S hS Zc.1.ι ∧ Disjoint
        (subspacePointSet B S hS Y.1 (Subfunctor.range j))
        (subspacePointSet B S hS Y.1 Zc.1) ∧ IsBlowupAlong B S hS Zc b ∧
      IsOpenImmersion B S hS (strictTransformSpaceToBlowUp B S hS (closedSubspaceFirst B S hS p g
        (schemeTheoreticImage B S hS γ.hom (AlgebraicSpaces.fiberProduct B S hS p g).2)) b
          (Zc.1.preimage b.hom)).hom := by
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  have hYqc := isQuasiCompactSpace_source_of_isQuasiCompact B S hS T.2 hTqc hp.isFiniteType.2
  have hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS Y.2 hTqs
      (isQuasiSeparated_of_isSeparated B S hS hp.isSeparated)
  have hV := isOpenSubspace_subfunctorRange B S hS V.2 hj
  have hVqc := (isQuasiCompactSpace_source_of_isQuasiCompact B S hS Y.2 hYqc hjqc).of_iso B S hS
    (asIso (Subfunctor.toRange j))
  have hsep : IsSeparated B S hS (fiberProductFirst B S hS p g).hom :=
    isSeparated_pullback_fst_of_snd B S hS g.hom p.hom (isSeparated_pullback B S hS _ _ hgsep)
  have hft : IsFiniteType B S hS (fiberProductFirst B S hS p g).hom :=
    IsFiniteType.of_isPullback B S hS (IsPullback.of_hasPullback p.hom g.hom) U.2 T.2 hgft
  let Z := schemeTheoreticImage B S hS γ.hom (AlgebraicSpaces.fiberProduct B S hS p g).2
  obtain ⟨Y', b, Zc, hfp, hdisj, hbl, -, hopen⟩ :=
    exists_isBlowupAlong_isOpenImmersion_strictTransformSpaceToBlowUp
      (closedSubspaceFirst B S hS p g Z) ⟨_, hV⟩ hYqc hYqs hVqc
      (isFiniteType_comp' B S hS _ _ (AlgebraicSpaces.fiberProduct B S hS p g).2 Y.2
        (isFiniteType_of_isClosedImmersion B S hS _ Z.2.2) hft)
      (isSeparated_comp B S hS _ _ (isSeparated_of_isClosedImmersion B S hS _ Z.2.2) hsep)
      (isIso_pullback_snd_schemeTheoreticImage_comp (AlgebraicSpaces.fiberProduct B S hS p g).2
        Y.2 hV
        ((isQuasiCompact_iff_isQuasiCompactSpace_openSubspace B S hS Y hYqc hYqs ⟨_, hV⟩).2 hVqc)
        hsep hγ)
  exact ⟨Y', b, Zc, hfp, hdisj, hbl, hopen⟩

/-- Let `b : Y' ⟶ Y` be the blowup in a closed subspace `Zc`, and `γ : V ⟶ Y ×_T U` a morphism which
factors by `k` through a closed subspace `Z` and whose composite to `Y` factors through an open
subspace off `Zc`.  A lift `V ⟶ Y'` of this composite comes from a morphism to the strict transform
of `Z` over `k`. -/
private theorem exists_lift_strictTransformSpace {T U V Y Y' : AlgebraicSpaces B S hS} (p : Y ⟶ T)
    (g : U ⟶ T) {Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p g).1}
    {b : Y' ⟶ Y}
    {Vo : OpenSubspaces B S hS Y.1} {Zc : ClosedSubspaces B S hS Y.1}
    (hbl : IsBlowupAlong B S hS Zc b)
    (hdisj : Disjoint (subspacePointSet B S hS Y.1 Vo.1) (subspacePointSet B S hS Y.1 Zc.1))
    {γ : V ⟶ AlgebraicSpaces.fiberProduct B S hS p g} {k : V.1 ⟶ Z.1.toFunctor}
    (hk : k ≫ Z.1.ι = γ.hom)
    (hγ : Subfunctor.range (γ.hom ≫ (fiberProductFirst B S hS p g).hom) ≤ Vo.1) {l : V.1 ⟶ Y'.1}
    (hl : l ≫ b.hom = γ.hom ≫ (fiberProductFirst B S hS p g).hom) :
    ∃ w : V.1 ⟶ (strictTransformSpace B S hS (closedSubspaceFirst B S hS p g Z) b
        (Zc.1.preimage b.hom)).1,
      w ≫ (strictTransformSpaceToBlowUp B S hS (closedSubspaceFirst B S hS p g Z) b
        (Zc.1.preimage b.hom)).hom = l ∧
      w ≫ (strictTransformSpaceι B S hS (closedSubspaceFirst B S hS p g Z) b
          (Zc.1.preimage b.hom)).hom ≫
        (strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p g Z) b).hom = k := by
  obtain ⟨w₀, hw₁, hw₂, hw₃⟩ := exists_lift_strictTransformPullback B S hS p g Vo Zc b hdisj Z γ
    k hk (pullback.lift γ.hom l hl.symm) (pullback.lift_fst _ _ _) hγ
  have hw₀ : w₀ ≫ (strictTransformPullbackToBlowUp B S hS (closedSubspaceFirst B S hS p g Z)
      b).hom = l := by
    have hamb : strictTransformToAmbient B S hS p g b Z ≫
        (strictTransformPullbackToBlowUp B S hS (fiberProductFirst B S hS p g) b).hom =
      (strictTransformPullbackToBlowUp B S hS (closedSubspaceFirst B S hS p g Z) b).hom :=
      pullback.lift_snd _ _ _
    rw [← hamb, ← Category.assoc, hw₁]
    exact pullback.lift_snd _ _ _
  have hle := hw₃.trans
    (preimage_openComplement_le_strictTransform_of_isBlowupAlong B S hS _ b Zc hbl)
  have hwι := Subfunctor.lift_ι w₀ hle
  refine ⟨Subfunctor.lift w₀ hle, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hwι).trans hw₀)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hwι).trans hw₂)

/-- Let `p : Y ⟶ T` and `b : Y' ⟶ Y` be proper and `Z ⊆ Y ×_T U` a closed subspace.  Then the strict
transform of `Z` in `Z ×_Y Y'` is proper over `U`. -/
private theorem isProper_strictTransformSpace_comp_snd {T U Y Y' : AlgebraicSpaces B S hS}
    {p : Y ⟶ T} (g : U ⟶ T) (hp : IsProper B S hS p.hom)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p g).1) {b : Y' ⟶ Y}
    (hb : IsProper B S hS b.hom) (E : Subfunctor Y'.1) :
    IsProper B S hS ((strictTransform B S hS (closedSubspaceFirst B S hS p g Z) b E).1.ι ≫
      (strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p g Z) b).hom ≫ Z.1.ι ≫
        pullback.snd p.hom g.hom) := by
  have hS' := (strictTransform B S hS (closedSubspaceFirst B S hS p g Z) b E).2
  have hPb := (strictTransformPullback B S hS (closedSubspaceFirst B S hS p g Z) b).2
  have hP := (AlgebraicSpaces.fiberProduct B S hS p g).2
  refine isProper_comp' B S hS _ _ hPb U.2 (isProper_of_isClosedImmersion B S hS
    hS'.1 hPb _ hS'.2) ?_
  refine isProper_comp' B S hS _ _ Z.2.1 U.2
    (isProper_pullback_fst B S hS Y'.2 Y.2 Z.2.1 b.hom _ hb) ?_
  refine isProper_comp' B S hS _ _ hP U.2 (isProper_of_isClosedImmersion B S hS Z.2.1 hP _ Z.2.2) ?_
  exact (isProper_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS p g) hp

/-- Let `Z ⊆ Y ×_T U` be a closed subspace and `b : Y' ⟶ Y` a morphism.  The strict transform of `Z`
maps to `T` through `U` as through `Y'`. -/
private theorem strictTransformSpace_comp_snd_comp {T U Y Y' : AlgebraicSpaces B S hS} (p : Y ⟶ T)
    (g : U ⟶ T) (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p g).1)
    (b : Y' ⟶ Y) (E : Subfunctor Y'.1) :
    ((strictTransform B S hS (closedSubspaceFirst B S hS p g Z) b E).1.ι ≫
      (strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p g Z) b).hom ≫ Z.1.ι ≫
        pullback.snd p.hom g.hom) ≫ g.hom =
      (strictTransformSpaceToBlowUp B S hS (closedSubspaceFirst B S hS p g Z) b E).hom ≫ b.hom ≫
        p.hom := by
  have h₁ : pullback.snd p.hom g.hom ≫ g.hom = (fiberProductFirst B S hS p g).hom ≫ p.hom :=
    pullback.condition.symm
  have h₂ : (strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p g Z) b).hom ≫
      Z.1.ι ≫ (fiberProductFirst B S hS p g).hom =
      (strictTransformPullbackToBlowUp B S hS (closedSubspaceFirst B S hS p g Z) b).hom ≫ b.hom :=
    pullback.condition
  exact congrArg ((strictTransform B S hS (closedSubspaceFirst B S hS p g Z) b E).1.ι ≫ ·)
    ((congrArg ((strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p g Z) b).hom ≫
      Z.1.ι ≫ ·) h₁).trans (congrArg (· ≫ p.hom) h₂))

/-- Let `T` be a quasi-compact and quasi-separated algebraic space, `g : U ⟶ T` separated and of
finite type, `f : V ⟶ U` a morphism, and `j : V ⟶ Y` a quasi-compact open immersion over `T` with `p
: Y ⟶ T` proper.  Then there are a `V`-admissible blowup `b : Y' ⟶ Y`, an open subspace `V'` of `Y'`
and a lift `e : V ⟶ V'` of `j` whose image is the preimage of `V`, such that `f` extends to a proper
morphism `q : V' ⟶ U` over `T`.  The Stacks Project states this for `f` étale. -/
@[stacks 0F4A]
theorem exists_isAdmissibleBlowup_isProper_extension {T U V Y : AlgebraicSpaces B S hS}
    (hTqc : IsQuasiCompactSpace B S hS T.1) (hTqs : IsAbsolutelyQuasiSeparated B S hS T.1)
    (g : U.1 ⟶ T.1) (hgft : IsFiniteType B S hS g) (hgsep : IsSeparated B S hS g)
    (f : V.1 ⟶ U.1) (j : V.1 ⟶ Y.1) (p : Y.1 ⟶ T.1) (hj : IsOpenImmersion B S hS j)
    (hjqc : IsQuasiCompact B S hS j) (hp : IsProper B S hS p) (hcomm : j ≫ p = f ≫ g) :
    ∃ (Y' : AlgebraicSpaces B S hS) (b : Y' ⟶ Y),
      IsAdmissibleBlowup B S hS
        ⟨Subfunctor.range j, isOpenSubspace_subfunctorRange B S hS V.2 hj⟩ b ∧
      ∃ (V' : OpenSubspaces B S hS Y'.1) (e : V.1 ⟶ V'.1.toFunctor) (q : V'.1.toFunctor ⟶ U.1),
        Subfunctor.range (e ≫ V'.1.ι) = (Subfunctor.range j).preimage b.hom ∧
          e ≫ V'.1.ι ≫ b.hom = j ∧ IsProper B S hS q ∧ e ≫ q = f ∧
            q ≫ g = V'.1.ι ≫ b.hom ≫ p := by
  let pB : Y ⟶ T := ObjectProperty.homMk p
  let gB : U ⟶ T := ObjectProperty.homMk g
  let γ : V ⟶ AlgebraicSpaces.fiberProduct B S hS pB gB :=
    ObjectProperty.homMk (pullback.lift j f hcomm)
  have hγ : γ.hom ≫ (fiberProductFirst B S hS pB gB).hom = j := pullback.lift_fst _ _ _
  obtain ⟨Y', b, Zc, hfp, hdisj, hbl, hopen⟩ :=
    exists_isBlowupAlong_isOpenImmersion_of_isOpenImmersion hTqc hTqs (g := gB) hgft hgsep
      (p := pB) hp hj hjqc hγ
  obtain ⟨l, hlb, hlr⟩ := exists_lift_range_eq_preimage_of_isBlowupAlong V.2 hbl j hdisj
  let Zi := schemeTheoreticImage B S hS γ.hom (AlgebraicSpaces.fiberProduct B S hS pB gB).2
  obtain ⟨w, hwl, hwk⟩ := exists_lift_strictTransformSpace pB gB
    (Vo := ⟨Subfunctor.range j, isOpenSubspace_subfunctorRange B S hS V.2 hj⟩) (Z := Zi)
    hbl hdisj (toSchemeTheoreticImage_ι B S hS γ.hom) (by rw [hγ]) (hlb.trans hγ.symm)
  let σ := (strictTransformSpaceToBlowUp B S hS (closedSubspaceFirst B S hS pB gB Zi) b
    (Zc.1.preimage b.hom)).hom
  have : Mono σ := mono_of_presheaf_isOpenImmersion hopen
  have hwe : (w ≫ Subfunctor.toRange σ) ≫ (Subfunctor.range σ).ι = l :=
    (congrArg (w ≫ ·) (Subfunctor.toRange_ι σ)).trans hwl
  refine ⟨Y', b, isAdmissibleBlowup_of_isBlowupAlong hfp hdisj hbl,
    ⟨_, isOpenSubspace_subfunctorRange B S hS (strictTransform B S hS _ b _).2.1 hopen⟩,
    w ≫ Subfunctor.toRange σ, inv (Subfunctor.toRange σ) ≫ _, by rw [hwe, hlr],
    by rw [← Category.assoc, hwe, hlb],
    isProper_comp' B S hS _ _ (strictTransform B S hS _ b _).2.1 U.2 (isProper_of_isIso B S hS _)
      (isProper_strictTransformSpace_comp_snd gB hp _
        (isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Zc b hfp hbl) _), ?_, ?_⟩
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact (congrArg (· ≫ Zi.1.ι ≫ pullback.snd p g) hwk).trans ((congrArg (· ≫ pullback.snd p g)
      (toSchemeTheoreticImage_ι B S hS γ.hom)).trans (pullback.lift_snd _ _ _))
  · rw [Category.assoc, IsIso.inv_comp_eq, Subfunctor.toRange_ι_assoc]
    exact strictTransformSpace_comp_snd_comp pB gB _ b _

end AlgebraicGeometry.Space
