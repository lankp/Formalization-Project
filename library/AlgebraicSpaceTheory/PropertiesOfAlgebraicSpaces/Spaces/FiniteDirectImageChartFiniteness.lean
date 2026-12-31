/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteDirectImageChartFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous

/-!
# Finiteness of the sections of a direct image along a finite morphism

For a finite morphism `f : X ⟶ Y` of algebraic spaces and an affine étale chart `A` of `Y`, the
ring `𝒪_X(A ×_Y X)` is a finite `𝒪_Y(A)`-module.

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeChartRingHom`: the pullback of regular functions
  `𝒪_Y(A) ⟶ 𝒪_X(A ×_Y X)`.

## Main results

* `AlgebraicGeometry.Space.finite_smallBaseChangeChartRingHom`: it is finite when `f` is finite and
  `A` is affine.

## References

* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The pullback of regular functions `𝒪_Y(A) ⟶ 𝒪_X(A ×_Y X)` along the projection, for an étale
chart `A` of `Y`. -/
noncomputable abbrev smallBaseChangeChartRingHom (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1) :
    chartRing B S hS Y.1 Y.2 A →+*
      chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hrep).obj A) :=
  ((smallBaseChangeSharp B S hS f hrep).hom.app (op A)).hom

/-- The map `smallBaseChangeChartRingHom` is the map on global functions of the projection
`A ×_Y X ⟶ A`. -/
theorem smallBaseChangeChartRingHom_eq (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1) :
    smallBaseChangeChartRingHom B S hS f hrep A =
      ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom)).appTop.hom :=
  congrArg CommRingCat.Hom.hom
    (Scheme.Γ_map_op ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom)))

/-- For a finite morphism `f : X ⟶ Y` of algebraic spaces and an affine étale chart `A` of `Y`, the
ring `𝒪_X(A ×_Y X)` is a finite `𝒪_Y(A)`-module. -/
theorem finite_smallBaseChangeChartRingHom (f : X ⟶ Y) (hf : IsFinite B S hS f.hom)
    (hrep : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1)
    (hA : IsAffine (chartScheme A)) :
    (smallBaseChangeChartRingHom B S hS f hrep A).Finite := by
  have : _root_.AlgebraicGeometry.IsFinite
      ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom)) :=
    (presheaf_isFinite_of_isFinite f.hom hrep hf).property A.1.hom (hrep.fst A.1.hom)
      (hrep.snd A.1.hom) (hrep.isPullback A.1.hom)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A.obj.left) := hA
  rw [smallBaseChangeChartRingHom_eq]
  exact Scheme.Hom.finite_appTop ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom))

end AlgebraicGeometry.Space
