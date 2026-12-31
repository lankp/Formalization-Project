/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/Permanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.HasCompactification
public import Preliminaries.Categories.SubfunctorFactor
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.Varieties.CurveLocalRing.Basic

/-!
# Compactifications of closed subspaces and base changes

## Main results

* `AlgebraicGeometry.Space.HasCompactification.isIso_comp`,
  `AlgebraicGeometry.Space.HasCompactification.of_isClosedImmersion`: an isomorphism or a closed
  immersion followed by a morphism with a compactification has a compactification
* `AlgebraicGeometry.Space.HasCompactification.of_isPullback`: so has a base change

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

namespace HasCompactification

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An isomorphism followed by a morphism with a compactification has a compactification. -/
theorem isIso_comp {X X' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : X' ⟶ X) [IsIso e]
    {f : X ⟶ Y} (hf : HasCompactification B S hS f) : HasCompactification B S hS (e ≫ f) := by
  obtain ⟨Xc, j, p, hXc, hj, hjqc, hp, rfl⟩ := hf
  rw [← Category.assoc]
  exact of_isOpenImmersion_isProper (e ≫ j) p hXc
    (isOpenImmersion_comp B S hS e j (isOpenImmersion_of_isIso B S hS e) hj)
    (isQuasiCompact_isIso_comp B S hS e hjqc) hp

/-- A closed immersion followed by a morphism with a compactification has a compactification. -/
theorem of_isClosedImmersion {Z X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (i : Z ⟶ X)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hi : IsClosedImmersion B S hS i) {f : X ⟶ Y} (hf : HasCompactification B S hS f) :
    HasCompactification B S hS (i ≫ f) := by
  obtain ⟨X', j, p, hX', hj, hjqc, hp, rfl⟩ := hf
  have hk : IsImmersion B S hS (i ≫ j) :=
    isImmersion_comp B S hS i j (isImmersion_of_isClosedImmersion B S hS hi)
      (isImmersion_of_isOpenImmersion B S hS hj)
  have hkqc : IsQuasiCompact B S hS (i ≫ j) :=
    isQuasiCompact_comp B S hS hX hX' _ _ (isQuasiCompact_of_isClosedImmersion' B S hS hi) hjqc
  have hC := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (i ≫ j) hX'
  have hCp : IsProper B S hS ((schemeTheoreticImageSubfunctor B S hS (i ≫ j)).ι ≫ p) :=
    isProper_comp' B S hS _ p hX' hY
      (isProper_of_isClosedImmersion B S hS hC.1 hX' _ hC.2) hp
  have h := of_isOpenImmersion_isProper (toSchemeTheoreticImage B S hS (i ≫ j)) _ hC.1
    (isOpenImmersion_toSchemeTheoreticImage B S hS hX' (i ≫ j) hk hkqc)
    (isQuasiCompact_toSchemeTheoreticImage B S hS (i ≫ j) hkqc) hCp
  rwa [← Category.assoc, toSchemeTheoreticImage_ι, Category.assoc] at h

/-- A base change of a morphism with a compactification has a compactification. -/
theorem of_isPullback {X Y X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {q : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback q f' f g)
    (hY : IsAlgebraicSpace B S hS Y) (hY' : IsAlgebraicSpace B S hS Y')
    (hf : HasCompactification B S hS f) : HasCompactification B S hS f' := by
  obtain ⟨Xc, j, p, hXc, hj, hjqc, hp, rfl⟩ := hf
  have hbot : IsPullback (pullback.fst p g) (pullback.snd p g) p g :=
    IsPullback.of_hasPullback p g
  have hP : IsAlgebraicSpace B S hS (pullback p g) :=
    isAlgebraicSpace_pullback B S hS p g hXc hY' hY
  have hp' : IsProper B S hS (pullback.snd p g) :=
    isProper_of_isPullback B S hS hP hXc hY' hY hbot hp
  let ℓ : X' ⟶ pullback p g := pullback.lift (q ≫ j) f' ((Category.assoc _ _ _).trans sq.w)
  have hℓsnd : ℓ ≫ pullback.snd p g = f' := pullback.lift_snd _ _ _
  have htop : IsPullback q ℓ j (pullback.fst p g) :=
    IsPullback.of_bot (by rwa [hℓsnd]) (pullback.lift_fst _ _ _).symm hbot
  have hℓ : IsOpenImmersion B S hS ℓ :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback htop hj
  have hℓqc : IsQuasiCompact B S hS ℓ := isQuasiCompact_of_isPullback B S hS htop hjqc
  exact of_eq hℓsnd (of_isOpenImmersion_isProper ℓ _ hP hℓ hℓqc hp')

end HasCompactification

end AlgebraicGeometry.Space
