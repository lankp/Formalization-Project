/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.ModulesOnSites.LocallyBijective
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.Divisors.IdealSheafSections
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapLocal
public import TriangulatedCategories.Defs

/-!
# The derived categories of an affine scheme and of its ring: the functors

Let `X` be an affine scheme with ring of global functions `A`, regarded as an algebraic space.  This
file defines the functor `Φ : D(A) ⥤ D(X)`, `M ↦ Lε_X^*(M^~)`, its right adjoint `RΓ(X, -)`, the
functor `RΓ(Y, -)` for a morphism `Y ⟶ X`, and, for a morphism of affine schemes, the comparison of
the derived pullback and direct image with the extension and the restriction of scalars.  The
functors on modules are in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Affine/Basic.lean`.

## Main definitions

* `DCAG.AlgebraicSpace.Affine.derivedAssociated`: the functor `Φ`.
* `DCAG.AlgebraicSpace.Affine.derivedSections`,
  `DCAG.AlgebraicSpace.Affine.derivedAssociatedAdjunction`: the adjunction `Φ ⊣ RΓ(X, -)`.
* `DCAG.AlgebraicSpace.Affine.globalSections`,
  `DCAG.AlgebraicSpace.Affine.derivedGlobalSections`: the functors `Γ(Y, -)` and
  `RΓ(Y, -)`, with values in the `A`-modules and in `D(A)`.
* `DCAG.AlgebraicSpace.Affine.derivedExtendScalars`,
  `DCAG.AlgebraicSpace.Affine.derivedRestrictScalars`,
  `DCAG.AlgebraicSpace.Affine.derivedExtendRestrictScalarsAdj`: the adjunction between
  `- ⊗^L_A A'` and the restriction of scalars.
* `DCAG.AlgebraicSpace.Affine.derivedAssociatedPullIso`: the isomorphism
  `Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')`.
* `DCAG.AlgebraicSpace.Affine.derivedAssociatedPushMap`: its mate `Φ ∘ res ⟶ Rg_* ∘ Φ'`.

## References

* [Lan26m] P. Lank, Lemma 2.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06Z0, 08DW, 0D6H and 0GMT.

## Tags

affine scheme, derived category, derived global sections, restriction of scalars
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries

namespace DCAG.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] isGrothendieckAbelian_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((toScheme B S hS).obj U)]

/-! ### The derived category of the ring -/

section Associated

variable [PreservesFiniteLimits (associated U)]

/-- **`Φ : D(R) ⥤ D(𝒪_{h_U})`**, the functor induced on derived categories by the exact functor
`M ↦ M^~` (AxiomMath's `representedAffineDerivedAssociated`, by its body). -/
def derivedAssociated :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⥤
      D B S hS (space U) :=
  (associated U).mapDerivedCategory

/-- `Φ` commutes with shifts (Mathlib's instance for `mapDerivedCategory`, read in the spelling
`D B S hS (space U)` of the target). -/
noncomputable instance instCommShiftDerivedAssociated : (derivedAssociated U).CommShift ℤ :=
  inferInstanceAs ((associated U).mapDerivedCategory.CommShift ℤ)

/-- `Φ` is triangulated (Mathlib's instance for `mapDerivedCategory`). -/
instance isTriangulated_derivedAssociated : (derivedAssociated U).IsTriangulated :=
  inferInstanceAs (associated U).mapDerivedCategory.IsTriangulated

end Associated

/-- The associated-module functor `M ↦ ε_X^*(M^~)` preserves finite limits: AxiomMath's
`preservesFiniteLimits_representedAffineAssociated`. -/
instance preservesFiniteLimits_associated : PreservesFiniteLimits (associated U) :=
  preservesFiniteLimits_representedAffineAssociated B S hS U

/-- The functor `RΓ(X, -) : D(X) ⥤ D(A)` of an affine scheme `X` with ring of global functions `A`:
AxiomMath's `representedAffineDerivedSections`, the right derived functor of `Γ(X, -)`. -/
def derivedSections :
    D B S hS (space U) ⥤ DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :=
  representedAffineDerivedSections B S hS U

/-- The adjunction `Φ ⊣ RΓ(X, -)`: AxiomMath's `representedAffineDerivedAdjunction`. -/
def derivedAssociatedAdjunction : derivedAssociated U ⊣ derivedSections U :=
  representedAffineDerivedAdjunction B S hS U

/-! ### Derived global sections -/

section GlobalSections

variable {Y : AlgebraicSpaces B S hS} (f : Y ⟶ space U)

/-- The functor `Γ(Y, -)` for a morphism `f : Y ⟶ X` to an affine scheme with ring of global
functions `A`: the functor `M ↦ Γ(X, f_*M) = Γ(Y, M)`, an `A`-module through `f`. -/
def globalSections :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) ⥤
      ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) :=
  modulePushforward B S hS f ⋙ sections U

/-- The functor `Γ(Y, -)` is additive. -/
instance additive_globalSections : (globalSections U f).Additive where
  map_add :=
    (congrArg (sections U).map (modulePushforward_additive B S hS f).map_add).trans
      (additive_sections U).map_add

/-- The functor `RΓ(Y, -) : D(Y) ⥤ D(A)` for a morphism `f : Y ⟶ X` to an affine scheme with ring of
global functions `A`: the right derived functor of `Γ(Y, -)`. -/
def derivedGlobalSections :
    D B S hS Y ⥤ DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :=
  DCAG.DerivedFunctor.totalRightDerived (globalSections U f)

end GlobalSections

/-! ### Morphisms of affine schemes -/

section RestrictScalars

variable {U' U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- The functor `- ⊗^L_A A' : D(A) ⥤ D(A')` for a morphism `g : X' ⟶ X` of affine schemes with rings
of global functions `A'` and `A`: AxiomMath's `representedAffineDerivedExtension`. -/
def derivedExtendScalars : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ⥤
    DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)) :=
  (representedAffineDerivedExtension B S hS g).functor

/-- The restriction of scalars `D(A') ⥤ D(A)` for a morphism `g : X' ⟶ X` of affine schemes with
rings of global functions `A'` and `A`. -/
def derivedRestrictScalars : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)) ⥤
    DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :=
  (ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategory

/-- The adjunction between `- ⊗^L_A A'` and the restriction of scalars: AxiomMath's
`totalDerivedExtensionScalarsAdjunction` ([Stacks, Tag 0GMT]). -/
def derivedExtendRestrictScalarsAdj : derivedExtendScalars g ⊣ derivedRestrictScalars g :=
  RingTheory.TorIndependence.totalDerivedExtensionScalarsAdjunction
    (representedAffineCommRingCatHom B S hS g).hom

/-- The isomorphism `Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` for a morphism `g : X' ⟶ X` of affine schemes:
AxiomMath's `representedAffineDerivedBaseChangeIso`. -/
def derivedAssociatedPullIso : derivedAssociated U ⋙ pull (schemeSpaceMap g) ≅
    derivedExtendScalars g ⋙ derivedAssociated U' :=
  representedAffineDerivedBaseChangeIso B S hS g

/-- The morphism `Φ ∘ res ⟶ Rg_* ∘ Φ'`, the mate of `Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` with respect to
the adjunctions `- ⊗^L_A A' ⊣ res` and `Lg^* ⊣ Rg_*`. -/
def derivedAssociatedPushMap : derivedRestrictScalars g ⋙ derivedAssociated U ⟶
    derivedAssociated U' ⋙ push (schemeSpaceMap g) :=
  mate (derivedExtendRestrictScalarsAdj g) (pullPushAdj (schemeSpaceMap g))
    (derivedAssociatedPullIso g).hom

end RestrictScalars

end DCAG.AlgebraicSpace.Affine
