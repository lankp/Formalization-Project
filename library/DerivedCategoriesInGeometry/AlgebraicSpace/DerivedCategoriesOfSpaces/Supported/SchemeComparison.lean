/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffineLiftStep
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedPerfectConverse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedPerfectPseudoCoherentTransport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedQuasicoherentDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import Preliminaries.Categories.ObjectProperty.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import TriangulatedCategories.Generation.CompactGenerationAdjunction

/-!
# `D_{qc,Z}` of a scheme on its Zariski and on its étale site

A scheme `T` of the big fppf site, regarded as the algebraic space `h_T` it represents, has the
same `D_{qc,Z}`: the derived category of `𝒪_T`-modules on the Zariski site with quasi-coherent
cohomology supported on `Z` is equivalent to the derived category of modules on the small étale
site of `h_T` with quasi-coherent cohomology supported on the points over `Z` ([Stacks, Tag 071Q]
with the supports of [Stacks, Tag 08GF]).  The equivalence is the derived associated-module
functor `ε^*` on underlying objects, and it preserves and reflects perfect objects ([Stacks,
Tag 08HG]) and compact objects.  This compares the two forms of [GL26, Example 2.2]:
`DCAG.AlgebraicSpace.quasiCoherentSupported_compactlyGenerated` for schemes and
`DCAG.AlgebraicSpace.dqcZ_compactlyGenerated` for algebraic spaces.

## Main definitions

* `DCAG.AlgebraicSpace.quasiCoherentSupportedEquivalence`:
  `D_{QCoh,Z}(𝒪_T) ≌ D_{qc,Z'}(h_T)`, with `Z'` the points of `h_T` over `Z`.
* `DCAG.AlgebraicSpace.quasiCoherentSupportedEquivalenceFunctorCompιIso`: its functor is
  `ε^*` on underlying objects.

## Main results

* `DCAG.AlgebraicSpace.isPerfect_quasiCoherentSupportedEquivalence_functor_obj_iff`,
  `DCAG.AlgebraicSpace.isCompactObject_quasiCoherentSupportedEquivalence_functor_obj_iff`:
  perfect and compact objects correspond.
* `DCAG.AlgebraicSpace.isQuasiCompactSpace_representedSpace`,
  `DCAG.AlgebraicSpace.isAbsolutelyQuasiSeparated_representedSpace`,
  `DCAG.AlgebraicSpace.isClosed_preimage_schemePointsHomeomorph`,
  `DCAG.AlgebraicSpace.isCompact_compl_preimage_schemePointsHomeomorph`: the hypotheses
  of the space form of Example 2.2 for `h_T` follow from those of the scheme form for `T`.
* `DCAG.AlgebraicSpace.exists_quasiCoherentSupportedEquivalence`: every scheme is such a
  `T`.

## Implementation notes

The model of the derived category is `HasDerivedCategory.standard`, the one of
`dqcZ_compactlyGenerated` and of AxiomMath's support lemmas.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
* [Stacks Project, Tag 08HG](https://stacks.math.columbia.edu/tag/08HG)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The scheme as an algebraic space -/

section Space

variable (T : BigFppfOver B S hS)

/-- The algebraic space represented by a quasi-compact scheme `T` is quasi-compact
(AxiomMath's `isQuasiCompact_yoneda_of_compact`). -/
theorem isQuasiCompactSpace_representedSpace
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)] :
    IsQuasiCompactSpace B S hS (representedSpace T).1 :=
  isQuasiCompact_yoneda_of_compact B S hS T inferInstance

/-- The algebraic space represented by a quasi-separated scheme `T` is absolutely
quasi-separated (AxiomMath's `isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace`). -/
theorem isAbsolutelyQuasiSeparated_representedSpace
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T)] :
    IsQuasiSeparatedSpace (representedSpace T) :=
  (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).2
    inferInstance

variable {T} {Z : Set ((BigFppfOver.toScheme B S hS).obj T)}

/-- The points of `h_T` over a closed subset of `T` form a closed subset (Stacks 03BX: the points
of `h_T` are homeomorphic to `T`). -/
theorem isClosed_preimage_schemePointsHomeomorph (hZ : IsClosed Z) :
    IsClosed (schemePointsHomeomorph B S hS T ⁻¹' Z) :=
  hZ.preimage (schemePointsHomeomorph B S hS T).continuous

/-- The points of `h_T` over a subset of `T` with quasi-compact complement have quasi-compact
complement (Stacks 03BX). -/
theorem isCompact_compl_preimage_schemePointsHomeomorph (hZc : _root_.IsCompact Zᶜ) :
    _root_.IsCompact (schemePointsHomeomorph B S hS T ⁻¹' Z)ᶜ := by
  rw [← Set.preimage_compl]
  exact (schemePointsHomeomorph B S hS T).isCompact_preimage.2 hZc

end Space

/-! ### The comparison of the two `D_{qc,Z}` -/

section Comparison

variable (T : BigFppfOver B S hS) (Z : Set ((BigFppfOver.toScheme B S hS).obj T))

/-- `D_{qc,W}(X)` is strictly full in `D_QCoh(𝒪_X)`. -/
theorem isClosedUnderIsomorphisms_quasicoherentDerivedSupportedOn (X : AlgebraicSpaces B S hS)
    (W : Set (points B S hS X.1)) :
    (quasicoherentDerivedSupportedOn X W).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ ObjectProperty.prop_of_iso (CohomologySupportedOn B S hS X.1 X.2 W)
    ((ObjectProperty.ι _).mapIso e) h⟩

/-- An object of `D_QCoh(𝒪_T)` has cohomology supported on `Z` if and only if its image in
`D_QCoh` of `h_T` has cohomology supported over `Z`: AxiomMath's
`cohomologySupportedOn_representedDerivedAssociatedModule` and its converse
`cohomologySupportedOn_of_representedDerivedAssociatedModule` (Stacks 08GF). -/
theorem inverseImage_quasicoherentDerivedSupportedOn_representedQuasicoherentDerivedEquivalence :
    (quasicoherentDerivedSupportedOn (representedSpace T)
        (schemePointsHomeomorph B S hS T ⁻¹' Z)).inverseImage
        (representedQuasicoherentDerivedEquivalence B S hS T).functor =
      (DCAG.Duality.derivedSupported ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf
        Z).inverseImage
        (DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T)).ι := by
  ext K
  have := AlgebraicGeometry.Space.isClosedUnderIsomorphisms_cohomologySupportedOn
    (representedSpace T) (schemePointsHomeomorph B S hS T ⁻¹' Z)
  refine (ObjectProperty.prop_iff_of_iso (CohomologySupportedOn B S hS _ _ _)
    (representedQuasicoherentDerivedEquivalenceFunctorObjIso B S hS T K)).trans
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact cohomologySupportedOn_of_representedDerivedAssociatedModule B S hS T K.obj K.2 Z h
  · exact cohomologySupportedOn_representedDerivedAssociatedModule B S hS T K.obj K.2 Z h

/-- **`D_{qc,Z}` of a scheme is `D_{qc,Z}` of the algebraic space it represents** ([Stacks,
Tag 071Q] with [Stacks, Tag 08GF]): for an object `T` of the big fppf site and `Z` a subset of
the scheme `T`, the derived category of `𝒪_T`-modules with quasi-coherent cohomology supported
on `Z` is equivalent to `D_{qc,Z'}(h_T)`, with `Z'` the points of `h_T` over `Z`.  It is the
restriction of AxiomMath's `representedQuasicoherentDerivedEquivalence` to the supported
objects. -/
noncomputable def quasiCoherentSupportedEquivalence :
    DCAG.Duality.QuasiCoherentSupportedDerivedCategory ((BigFppfOver.toScheme B S hS).obj T) Z ≌
      DqcZ (representedSpace T) (schemePointsHomeomorph B S hS T ⁻¹' Z) :=
  have := isClosedUnderIsomorphisms_quasicoherentDerivedSupportedOn (representedSpace T)
    (schemePointsHomeomorph B S hS T ⁻¹' Z)
  (ObjectProperty.inverseImageιEquivalence _ _).symm.trans
    ((representedQuasicoherentDerivedEquivalence B S hS T).congrFullSubcategory
      (inverseImage_quasicoherentDerivedSupportedOn_representedQuasicoherentDerivedEquivalence T Z))

/-- The functor of `quasiCoherentSupportedEquivalence` is, on underlying objects of the derived
categories, the derived associated-module functor `ε^*` of the represented algebraic space
(AxiomMath's `representedDerivedAssociatedModule`). -/
noncomputable def quasiCoherentSupportedEquivalenceFunctorCompιIso :
    (quasiCoherentSupportedEquivalence T Z).functor ⋙
        quasicoherentDerivedSupportedOnι (representedSpace T)
          (schemePointsHomeomorph B S hS T ⁻¹' Z) ≅
      (DCAG.Duality.quasiCoherentSupported ((BigFppfOver.toScheme B S hS).obj T) Z).ι ⋙
        representedDerivedAssociatedModule B S hS T :=
  Functor.isoWhiskerLeft
    (DCAG.Duality.quasiCoherentSupported ((BigFppfOver.toScheme B S hS).obj T) Z).ι
    (DCAG.DerivedQCoh.mapDerivedCategoryCompIso
      (SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      (representedSmallEtaleModuleEquivalence B S hS T).functor
      (SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
          (representedSmallEtaleModuleEquivalence B S hS T).functor)
      (Iso.refl _))

/-- `quasiCoherentSupportedEquivalence` preserves and reflects perfect objects ([Stacks,
Tag 08HG]: AxiomMath's `isPerfect_representedDerivedAssociatedModule` and its converse
`isPerfect_of_isPerfect_representedDerivedAssociatedModule`). -/
theorem isPerfect_quasiCoherentSupportedEquivalence_functor_obj_iff
    (K : DCAG.Duality.QuasiCoherentSupportedDerivedCategory
      ((BigFppfOver.toScheme B S hS).obj T) Z) :
    (smallEtaleRingedSite B S hS (representedSpace T).1 (representedSpace T).2).IsPerfect
        ((quasicoherentDerivedSupportedOnι _ _).obj
          ((quasiCoherentSupportedEquivalence T Z).functor.obj K)) ↔
      RingedSpace.IsPerfect (X := ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace) K.obj := by
  let i := (quasiCoherentSupportedEquivalenceFunctorCompιIso T Z).app K
  constructor
  · rintro ⟨E, hE, ⟨j⟩⟩
    exact isPerfect_of_isPerfect_representedDerivedAssociatedModule B S hS T K.obj K.2.1
      ⟨E, hE, ⟨j ≪≫ i⟩⟩
  · intro h
    obtain ⟨E, hE, ⟨j⟩⟩ := isPerfect_representedDerivedAssociatedModule B S hS T K.obj h
    exact ⟨E, hE, ⟨j ≪≫ i.symm⟩⟩

/-- The functor of `quasiCoherentSupportedEquivalence` is additive, as `ε^*` is. -/
instance instAdditiveQuasiCoherentSupportedEquivalenceFunctor :
    (quasiCoherentSupportedEquivalence T Z).functor.Additive :=
  have := additive_representedDerivedAssociatedModule B S hS T
  have : ((DCAG.Duality.quasiCoherentSupported ((BigFppfOver.toScheme B S hS).obj T) Z).ι ⋙
      representedDerivedAssociatedModule B S hS T).Additive :=
    ⟨(representedDerivedAssociatedModule B S hS T).map_add⟩
  have := Functor.additive_of_iso (quasiCoherentSupportedEquivalenceFunctorCompιIso T Z).symm
  Functor.additive_of_comp_faithful _
    (quasicoherentDerivedSupportedOnι (representedSpace T) (schemePointsHomeomorph B S hS T ⁻¹' Z))

/-- `quasiCoherentSupportedEquivalence` preserves and reflects compact objects. -/
theorem isCompactObject_quasiCoherentSupportedEquivalence_functor_obj_iff
    (K : DCAG.Duality.QuasiCoherentSupportedDerivedCategory
      ((BigFppfOver.toScheme B S hS).obj T) Z) :
    IsCompactObject.{u} ((quasiCoherentSupportedEquivalence T Z).functor.obj K) ↔
      IsCompactObject.{u} K :=
  (quasiCoherentSupportedEquivalence T Z).isCompactObject_functor_obj_iff K

end Comparison

/-- **Every scheme is represented on a big fppf site**: for a scheme `X` and `Z ⊆ X` there are a
big fppf site `B` containing `X` (AxiomMath's `BigFppfSite.exists_contains`) and the object
`T = (X, 𝟙 X)` of the site over `X`, whose underlying scheme is `X`, so that
`quasiCoherentSupportedEquivalence` identifies `D_{QCoh,Z}(𝒪_X)` with `D_{qc,Z'}(h_T)`. -/
theorem exists_quasiCoherentSupportedEquivalence (X : Scheme.{u}) (Z : Set X) :
    ∃ (B : BigFppfSite.{u}) (hX : B.Contains X),
      Nonempty (DCAG.Duality.QuasiCoherentSupportedDerivedCategory X Z ≌
        DqcZ (representedSpace (siteObject B X hX hX (𝟙 X)))
          (schemePointsHomeomorph B X hX (siteObject B X hX hX (𝟙 X)) ⁻¹' Z)) :=
  let ⟨B, hX⟩ := BigFppfSite.exists_contains X
  ⟨B, hX, ⟨quasiCoherentSupportedEquivalence (siteObject B X hX hX (𝟙 X)) Z⟩⟩

end DCAG.AlgebraicSpace
