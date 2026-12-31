/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerived
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedAlongEquivalences
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.EtaleCohomology.Descent.PropertyC
public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Derived direct images on algebraic spaces under relocalization

Let `g : T ⟶ S` be a morphism of a big fppf site, `f : X ⟶ Y` a morphism of algebraic spaces over
`T`, and `Λ f : Λ X ⟶ Λ Y` the same morphism over `S`. The derived direct image commutes with the
equivalences `ρ_X : D(𝒪_X) ≌ D(𝒪_{Λ X})` and `ρ_Y` of
`AlgebraicGeometry.Space.relocalizeDerivedFunctor`.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeModulePushforwardFunctorIso`:
  `f_* ⋙ E_Y ≅ E_X ⋙ (Λ f)_*` on modules.
* `AlgebraicGeometry.Space.relocalizeDerivedPushforwardIso`: `Rf_* ⋙ ρ_Y ≅ ρ_X ⋙ R(Λ f)_*`.
* `AlgebraicGeometry.Space.relocalizeDerivedPushforwardObjIso`: the same on one object.

## Tags

algebraic space, derived direct image, change of base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) {X Y : AlgebraicSpaces B T hT} (f : X ⟶ Y)

/-- The direct image of modules along `Λ f` is additive. -/
instance modulePushforward_relocalizeHom_additive :
    (modulePushforward B S hS (relocalizeHom B hT hS g f)).Additive :=
  modulePushforward_additive B S hS _

/-- `R(Λ f)_*` is the right derived functor of `(Λ f)_*`. -/
instance isRightDerivedFunctor_derivedModulePushforward_relocalizeHom :
    (derivedModulePushforward B S hS (relocalizeHom B hT hS g f)).IsRightDerivedFunctor
      (derivedModulePushforwardUnit B S hS (relocalizeHom B hT hS g f))
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS (relocalizeSpace B hT hS g X).1
        (relocalizeSpace B hT hS g X).2) (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_derivedModulePushforward B S hS _

/-- **The direct image of modules commutes with relocalization**: `E_Y ∘ f_* ≅ (Λ f)_* ∘ E_X` for
the equivalences `E_X : Mod(𝒪_X) ≌ Mod(𝒪_{Λ X})` and `E_Y`. -/
def relocalizeModulePushforwardFunctorIso :
    modulePushforward B T hT f ⋙ (relocalizeModulesEquivalence B hT hS g Y.1 Y.2).functor ≅
      (relocalizeModulesEquivalence B hT hS g X.1 X.2).functor ⋙
        modulePushforward B S hS (relocalizeHom B hT hS g f) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (relocalizeModulesEquivalence B hT hS g X.1 X.2).unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (relocalizeModulePushforwardIso B hT hS g f).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (relocalizeModulesEquivalence B hT hS g Y.1 Y.2).counitIso ≪≫
      Functor.rightUnitor _)

/-- **The derived direct image commutes with relocalization**: `ρ_Y ∘ Rf_* ≅ R(Λ f)_* ∘ ρ_X` for a
morphism `f : X ⟶ Y` of algebraic spaces over `T`. -/
def relocalizeDerivedPushforwardIso :
    derivedModulePushforward B T hT f ⋙ relocalizeDerivedFunctor B hT hS g Y.1 Y.2 ≅
      relocalizeDerivedFunctor B hT hS g X.1 X.2 ⋙
        derivedModulePushforward B S hS (relocalizeHom B hT hS g f) :=
  DCAG.DerivedFunctor.rightDerivedCompMapDerivedCategoryIso (modulePushforward B T hT f)
    (modulePushforward B S hS (relocalizeHom B hT hS g f))
    (relocalizeModulesEquivalence B hT hS g X.1 X.2).functor
    (relocalizeModulesEquivalence B hT hS g Y.1 Y.2).functor
    (relocalizeModulePushforwardFunctorIso B hT hS g f)
    (derivedModulePushforward B T hT f) (derivedModulePushforwardUnit B T hT f)
    (derivedModulePushforward B S hS (relocalizeHom B hT hS g f))
    (derivedModulePushforwardUnit B S hS (relocalizeHom B hT hS g f))

/-- `AlgebraicGeometry.Space.relocalizeDerivedPushforwardIso` on one object:
`ρ_Y (Rf_* K) ≅ R(Λ f)_* (ρ_X K)`. -/
def relocalizeDerivedPushforwardObjIso (K : DerivedCategory (Modules.{u, u} B T hT X.1 X.2)) :
    (relocalizeDerivedFunctor B hT hS g Y.1 Y.2).obj ((derivedModulePushforward B T hT f).obj K) ≅
      (derivedModulePushforward B S hS (relocalizeHom B hT hS g f)).obj
        ((relocalizeDerivedFunctor B hT hS g X.1 X.2).obj K) :=
  (relocalizeDerivedPushforwardIso B hT hS g f).app K

end AlgebraicGeometry.Space

end
