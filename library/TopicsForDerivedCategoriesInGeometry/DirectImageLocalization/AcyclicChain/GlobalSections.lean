/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedGlobalSections
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.SectionsLength
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# Derived global sections over a closed subscheme of the base

Let `f : Y ⟶ Spec A` and `h : Z ⟶ Y` be morphisms of algebraic spaces such that `f ∘ h` factors as
`p : Z ⟶ Spec A'` with `𝒪 ≅ Rp_*𝒪_Z`, followed by the closed immersion `Spec A' ⟶ Spec A` given by
a surjection `A ⟶ A'` with kernel `J`.  Then `RΓ(Y, Rh_*𝒪_Z) ≅ A / J` in `D(A)`.

## Main results

* `DCAG.DirectImageLocalization.nonempty_derivedGlobalSections_push_structureObj_iso`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Theorem 7.4.

## Tags

derived global sections, derived direct image, structure sheaf, restriction of scalars
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open DCAG.AlgebraicSpace DCAG.IntegralTransform
open DCAG.IntegralTransform.Elliptic

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y Z : AlgebraicSpaces B S hS}
  {U U' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')]

/-- `RΓ(X, 𝒪_X) ≅ A` for `X` affine with ring of global functions `A`. -/
private theorem nonempty_derivedSections_structureObj_iso :
    Nonempty ((Affine.derivedSections U).obj (structureObj (Affine.space U)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) 0).obj
        (ModuleCat.of _ Γ((toScheme B S hS).obj U, ⊤))) := by
  have := (Affine.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.1
    ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) 0).obj
      (ModuleCat.of _ Γ((toScheme B S hS).obj U, ⊤)))
  exact ⟨(Affine.derivedSections U).mapIso
    (representedAffineDerivedAssociatedSingleUnitIso B S hS U 0).symm ≪≫
      (asIso ((Affine.derivedAssociatedAdjunction U).unit.app _)).symm⟩

omit [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] in
/-- For a surjection `A ⟶ A'` with kernel `J`, the restriction of scalars of `A'` is `A / J`. -/
private theorem nonempty_derivedRestrictScalars_iso (c : U' ⟶ U)
    (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom) :
    Nonempty ((Affine.derivedRestrictScalars c).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)) 0).obj
          (ModuleCat.of _ Γ((toScheme B S hS).obj U', ⊤))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) 0).obj
        (ModuleCat.of _ (Γ((toScheme B S hS).obj U, ⊤) ⧸
          RingHom.ker ((toScheme B S hS).map c).appTop.hom))) := by
  let φ := ((toScheme B S hS).map c).appTop.hom
  let N := (ModuleCat.restrictScalars φ).obj (ModuleCat.of _ Γ((toScheme B S hS).obj U', ⊤))
  let l : Γ((toScheme B S hS).obj U, ⊤) →ₗ[Γ((toScheme B S hS).obj U, ⊤)] N :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := φ.map_mul }
  let e : (Γ((toScheme B S hS).obj U, ⊤) ⧸ RingHom.ker φ) ≃ₗ[Γ((toScheme B S hS).obj U, ⊤)] N :=
    l.quotKerEquivOfSurjective hs
  exact ⟨((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e.toModuleIso.symm⟩

/-- Let `f : Y ⟶ Spec A` and `h : Z ⟶ Y` be morphisms such that `f ∘ h` factors as
`p : Z ⟶ Spec A'` with `𝒪 ≅ Rp_*𝒪_Z`, followed by the morphism `c : Spec A' ⟶ Spec A` given by a
surjection `A ⟶ A'` with kernel `J`.  Then `RΓ(Y, Rh_*𝒪_Z) ≅ A / J` in `D(A)`. -/
theorem nonempty_derivedGlobalSections_push_structureObj_iso (f : Y ⟶ Affine.space U) (h : Z ⟶ Y)
    (c : U' ⟶ U) (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom)
    (p : Z ⟶ Affine.space U') (hu : IsStructureUnitIso p) (hpc : p ≫ schemeSpaceMap c = h ≫ f) :
    Nonempty ((Affine.derivedGlobalSections U f).obj ((push h).obj (structureObj Z)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) 0).obj
        (ModuleCat.of _ (Γ((toScheme B S hS).obj U, ⊤) ⧸
          RingHom.ker ((toScheme B S hS).map c).appTop.hom))) := by
  have : IsIso (structureUnit p) := hu
  have w : (push (h ≫ f)).obj (structureObj Z) =
      (push (p ≫ schemeSpaceMap c)).obj (structureObj Z) :=
    congrArg (fun q : Z ⟶ Affine.space U ↦ (push q).obj (structureObj Z)) hpc.symm
  obtain ⟨e₁⟩ := Affine.nonempty_derivedSections_push_iso c (Dqc_structureObj (Affine.space U'))
  obtain ⟨e₂⟩ := nonempty_derivedSections_structureObj_iso (U := U')
  obtain ⟨e₃⟩ := nonempty_derivedRestrictScalars_iso c hs
  exact ⟨((Affine.pushCompDerivedSectionsIso U f).app _).symm ≪≫ (Affine.derivedSections U).mapIso
    (((BaseChange.canonicalPushComp h f).app _).symm ≪≫ eqToIso w ≪≫
      (BaseChange.canonicalPushComp p (schemeSpaceMap c)).app _ ≪≫
        (push (schemeSpaceMap c)).mapIso (asIso (structureUnit p)).symm) ≪≫
      e₁ ≪≫ (Affine.derivedRestrictScalars c).mapIso e₂ ≪≫ e₃⟩

end DCAG.DirectImageLocalization
