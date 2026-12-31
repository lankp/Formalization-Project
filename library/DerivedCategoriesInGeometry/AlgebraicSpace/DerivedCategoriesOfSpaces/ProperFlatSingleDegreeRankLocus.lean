/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeStalks
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange

/-!
# Flat morphisms are Tor independent of every morphism

A flat morphism `f : X ⟶ Y` of algebraic spaces is Tor independent of every `g : Y' ⟶ Y`: the étale
local rings of `X` and `Y'` at compatible geometric points have no higher Tor over that of `Y`
([Stacks, Tag 08IP]).

## Main results

* `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`

## References

* [Stacks Project, Tag 08IP](https://stacks.math.columbia.edu/tag/08IP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A flat morphism is Tor independent of every morphism into its target.** If `f : X ⟶ Y` is
flat, then `X` and `Y'` are Tor independent over `Y` (Stacks 08IP) for every `g : Y' ⟶ Y`. -/
theorem torIndependent_of_isFlat_left {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hf : IsFlat B S hS f.hom) :
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom := by
  intro x y h
  refine ⟨etaleLocalRingMap X.2 f.hom x, etaleLocalRingMap Y'.2 g.hom y,
    etaleLocalRingMap_isEtaleLocalRingMap X.2 f.hom x,
    etaleLocalRingMap_isEtaleLocalRingMap Y'.2 g.hom y, ?_⟩
  exact @RingTheory.TorIndependence.torIndependent_of_flat_left _ _ _ _ _ _
    (etaleLocalRingMap X.2 f.hom x).toAlgebra
    ((eqToHom (congrArg (etaleLocalRing B S hS Y.1) h) ≫
      CommRingCat.ofHom (etaleLocalRingMap Y'.2 g.hom y)).hom).toAlgebra
    ((isFlat_iff_forall_etaleLocalRingMap_flat B S hS f).1 hf x)

end AlgebraicGeometry.Space

end
