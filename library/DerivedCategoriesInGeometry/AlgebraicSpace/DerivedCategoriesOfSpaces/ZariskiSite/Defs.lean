/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedHigherDirectImageComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffineLiftStep
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Morphisms.PseudoCoherent.RepresentedDerivedPullbackComparisonConstruction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDirectImageAcyclicity
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedPerfectGeneratorAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.RepresentedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import TriangulatedCategories.Defs

/-!
# The Zariski site and the small étale site of a scheme: the functors

Let `X` be a scheme and `ε_X` the morphism of ringed topoi from its small étale site to its Zariski
site, whose direct image restricts a sheaf to the open subschemes of `X`.  This file defines the
functors `ε_X^*`, `(ε_X)_*`, `Lε_X^*` and `R(ε_X)_*` with their adjunctions, and compares the
derived pullback and the derived direct image along a morphism of schemes on the two sites.

## Main definitions

* `DCAG.AlgebraicSpace.schemeAssociatedModule`,
  `DCAG.AlgebraicSpace.schemeRestrictionModule`,
  `DCAG.AlgebraicSpace.schemeAssociatedModuleAdjunction`: the adjunction `ε_X^* ⊣ (ε_X)_*`.
* `DCAG.AlgebraicSpace.schemeAssociated`, `DCAG.AlgebraicSpace.schemeRestriction`,
  `DCAG.AlgebraicSpace.schemeAssociatedAdjunction`: the adjunction `Lε_X^* ⊣ R(ε_X)_*`.
* `DCAG.AlgebraicSpace.schemeAssociatedStructureIso`: `Lε_X^*𝒪_{X_Zar} ≅ 𝒪_X`.
* `DCAG.AlgebraicSpace.etaleSiteObject`, `DCAG.AlgebraicSpace.etaleSiteHom`: an
  étale morphism `U ⟶ X`, and a morphism `U' ⟶ U` over `X`, in the small étale site of `X`.
* `DCAG.AlgebraicSpace.etaleSiteObjectFunctions`: the functions on `U ⟶ X` are `Γ(U, 𝒪_U)`.
* `DCAG.AlgebraicSpace.pullbackSectionsRestriction`: the restriction
  `Γ(U, φ^*F) ⟶ Γ(U', φ'^*F)`.
* `DCAG.AlgebraicSpace.schemeAssociatedPullIso`: the isomorphism
  `Lf^* ∘ Lε_X^* ≅ Lε_Y^* ∘ Lf_Zar^*`.
* `DCAG.AlgebraicSpace.schemeAssociatedPushMap`: its mate
  `Lε_X^* ∘ Rf_{Zar,*} ⟶ Rf_* ∘ Lε_Y^*`.
* `DCAG.AlgebraicSpace.schemePullStructureIso`,
  `DCAG.AlgebraicSpace.schemeStructureUnit`: the isomorphism `Lf^*𝒪_X ≅ 𝒪_Y` and the
  morphism `𝒪_X ⟶ Rf_*𝒪_Y` on the Zariski sites.

## References

* [Lan26m] P. Lank, Lemma 2.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DX, 071Q, 07A6 and 08FA.

## Tags

Zariski site, small étale site, derived pullback, derived direct image
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-! ### The adjunctions between the two sites -/

/-- The associated-module functor `ε^*` from the `𝒪_T`-modules to the modules on the small étale
site of `h_T`: AxiomMath's `representedAssociatedModule`, with values in the category whose derived
category is the library's `D`. -/
def schemeAssociatedModule : ((BigFppfOver.toScheme B S hS).obj T).Modules ⥤
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T)) :=
  representedAssociatedModule B S hS T (schemeSpace T).property

instance : PreservesFiniteLimits (schemeAssociatedModule T) :=
  preservesFiniteLimits_representedAssociatedModule B S hS T (schemeSpace T).property

instance : PreservesFiniteColimits (schemeAssociatedModule T) :=
  preservesFiniteColimits_representedAssociatedModule B S hS T (schemeSpace T).property

instance : (schemeAssociatedModule T).Additive :=
  additive_representedAssociatedModule B S hS T (schemeSpace T).property

/-- The derived associated-module functor `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` of the algebraic space
represented by a scheme `T`: AxiomMath's `representedDerivedAssociatedModule`, with values in the
library's `D`. -/
def schemeAssociated : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules ⥤
    D B S hS (schemeSpace T) :=
  representedDerivedAssociatedModule B S hS T

instance : (schemeAssociated T).CommShift ℤ :=
  commShift_representedDerivedAssociatedModule B S hS T

instance : (schemeAssociated T).IsTriangulated :=
  isTriangulated_representedDerivedAssociatedModule B S hS T

/-- The functor `R(ε_X)_* : D(X) ⥤ D(X_Zar)`, for a scheme `X`: AxiomMath's
`representedZariskiDerivedPushforward`, with values in the derived category of `𝒪_X`-modules. -/
def schemeRestriction :
    D B S hS (schemeSpace T) ⥤ DerivedCategory ((toScheme B S hS).obj T).Modules :=
  representedZariskiDerivedPushforward B S hS T

/-- The adjunction `Lε_X^* ⊣ R(ε_X)_*` ([Stacks, Tag 07A6]), AxiomMath's
`representedZariskiDerivedAdjunction`. -/
def schemeAssociatedAdjunction : schemeAssociated T ⊣ schemeRestriction T :=
  (representedZariskiDerivedAdjunction B S hS T).ofNatIsoLeft
    (representedZariskiDerivedPullbackIsoAssociatedModule T)

/-- The isomorphism `Lε_X^*𝒪_{X_Zar} ≅ 𝒪_X`. -/
def schemeAssociatedStructureIso :
    (schemeAssociated T).obj (Scheme.Modules.structureSheaf ((toScheme B S hS).obj T)) ≅
      structureObj (schemeSpace T) :=
  ((schemeAssociatedModule T).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) 0).mapIso
      (representedAssociatedModuleObjUnitIso B S hS T (schemeSpace T).property)

/-- The functor `(ε_X)_*` from the modules on the small étale site of a scheme `X` to the
`𝒪_X`-modules: AxiomMath's `representedZariskiDirectImageSchemeModules`. -/
def schemeRestrictionModule :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T)) ⥤
      ((toScheme B S hS).obj T).Modules :=
  representedZariskiDirectImageSchemeModules B S hS T

/-- The adjunction `ε_X^* ⊣ (ε_X)_*`, AxiomMath's `representedAssociatedModuleZariskiAdjunction`. -/
def schemeAssociatedModuleAdjunction : schemeAssociatedModule T ⊣ schemeRestrictionModule T :=
  representedAssociatedModuleZariskiAdjunction B S hS T

/-! ### Sections over étale morphisms -/

/-- The object of the small étale site of a scheme `X` given by an étale morphism `φ : U ⟶ X` of
schemes. -/
def etaleSiteObject {T V : BigFppfOver B S hS} (φ : V ⟶ T)
    (hφ : Etale ((toScheme B S hS).map φ)) : SmallEtale B S hS (schemeSpace T).1 :=
  ⟨CostructuredArrow.mk (yoneda.map φ),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (etale_yoneda B S hS φ hφ)⟩

/-- The morphism of the small étale site of `X` given by a morphism `U' ⟶ U` over `X`. -/
def etaleSiteHom {T V V' : BigFppfOver B S hS} {φ : V ⟶ T} {φ' : V' ⟶ T}
    (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ')) (g : V' ⟶ V)
    (hg : g ≫ φ = φ') : etaleSiteObject φ' hφ' ⟶ etaleSiteObject φ hφ :=
  ObjectProperty.homMk (CostructuredArrow.homMk g (by
    change yoneda.map g ≫ yoneda.map φ = yoneda.map φ'
    rw [← Functor.map_comp, hg]))

/-- The morphism of schemes over `X` underlying a morphism `U' ⟶ U` over `X`. -/
def schemeOverHom {T V V' : BigFppfOver B S hS} {φ : V ⟶ T} {φ' : V' ⟶ T} (g : V' ⟶ V)
    (hg : g ≫ φ = φ') :
    Over.mk ((toScheme B S hS).map φ') ⟶ Over.mk ((toScheme B S hS).map φ) :=
  Over.homMk ((toScheme B S hS).map g) (by simp [← hg])

/-- The restriction `Γ(U, φ^*F) ⟶ Γ(U', φ'^*F)` along a morphism `g : U' ⟶ U` over `X`, the
pullback of sections along `g` and the isomorphism `g^*φ^*F ≅ φ'^*F`: AxiomMath's
`pullbackSectionsMap`. -/
def pullbackSectionsRestriction {T V V' : BigFppfOver B S hS}
    (F : ((toScheme B S hS).obj T).Modules) {φ : V ⟶ T} {φ' : V' ⟶ T} (g : V' ⟶ V)
    (hg : g ≫ φ = φ') :
    Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ)).obj F, ⊤) ⟶
      Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ')).obj F, ⊤) :=
  pullbackSectionsMap (X := Over.mk ((toScheme B S hS).map φ'))
    (Y := Over.mk ((toScheme B S hS).map φ)) F (schemeOverHom g hg)

/-- The functions on the object `φ : U ⟶ X` of the small étale site of `X` are `Γ(U, 𝒪_U)`. -/
def etaleSiteObjectFunctions {T V : BigFppfOver B S hS} (φ : V ⟶ T)
    (hφ : Etale ((toScheme B S hS).map φ)) :
    Γ((toScheme B S hS).obj V, ⊤) ≃+*
      (ringedToposStructureRingSheaf B S hS (schemeSpace T)).obj.obj (op (etaleSiteObject φ hφ)) :=
  RingEquiv.refl _

/-! ### Morphisms of schemes -/

/-- The isomorphism `θ : Lf^* ∘ Lε_X^* ≅ Lε_Y^* ∘ Lf_Zar^*` for a morphism of schemes `f : Y ⟶ X`:
AxiomMath's `representedDerivedPullbackComparisonIso`. -/
def schemeAssociatedPullIso {Y X : BigFppfOver B S hS} (f : Y ⟶ X) :
    schemeAssociated X ⋙ pull (schemeSpaceMap f) ≅
    Scheme.Modules.derivedPullback ((toScheme B S hS).map f) ⋙ schemeAssociated Y :=
  representedDerivedPullbackComparisonIso f

/-- The morphism `ρ : Lε_X^* ∘ Rf_{Zar,*} ⟶ Rf_* ∘ Lε_Y^*`, the mate of `θ` with respect to the
adjunctions `Lf_Zar^* ⊣ Rf_{Zar,*}` and `Lf^* ⊣ Rf_*`. -/
def schemeAssociatedPushMap {Y X : BigFppfOver B S hS} (f : Y ⟶ X) :
    Scheme.Modules.derivedPushforward ((toScheme B S hS).map f) ⋙ schemeAssociated X ⟶
      schemeAssociated Y ⋙ push (schemeSpaceMap f) :=
  mate (Scheme.Modules.derivedPullbackPushforwardAdjunction ((toScheme B S hS).map f))
    (pullPushAdj (schemeSpaceMap f)) (schemeAssociatedPullIso f).hom

/-- The isomorphism `Lf^*𝒪_X ≅ 𝒪_Y` on the Zariski sites for a morphism of schemes `f : Y ⟶ X`:
AxiomMath's `derivedPullbackUnitIso`. -/
def schemePullStructureIso {Y X : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.derivedPullback f).obj (Scheme.Modules.structureSheaf X) ≅
      Scheme.Modules.structureSheaf Y :=
  DCAG.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIso f.toLRSHom.toShHom

/-- The morphism `𝒪_X ⟶ Rf_*𝒪_Y` in `D(X_Zar)` for a morphism of schemes `f : Y ⟶ X`: the unit of
`Lf^* ⊣ Rf_*` at `𝒪_X` followed by `Rf_*` of the isomorphism `Lf^*𝒪_X ≅ 𝒪_Y`. -/
def schemeStructureUnit {Y X : Scheme.{u}} (f : Y ⟶ X) :
    Scheme.Modules.structureSheaf X ⟶
      (Scheme.Modules.derivedPushforward f).obj (Scheme.Modules.structureSheaf Y) :=
  (Scheme.Modules.derivedPullbackPushforwardAdjunction f).unit.app
      (Scheme.Modules.structureSheaf X) ≫
    (Scheme.Modules.derivedPushforward f).map (schemePullStructureIso f).hom

end DCAG.AlgebraicSpace
