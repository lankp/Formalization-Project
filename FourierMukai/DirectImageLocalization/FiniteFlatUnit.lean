/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Affine.DerivedRestrictScalars
public import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.SplitUnit
import FourierMukai.ForStacks.RingTheory.Flat.FiniteSplit

/-!
# The unit of a finite flat morphism of affine schemes

Let `g : Spec A' ⟶ Spec A` be finite, flat and surjective, with `A` Noetherian.  Under the
equivalence between quasi-coherent modules and `A`-modules, the unit `𝒪 ⟶ Rg_*𝒪` corresponds to the
homomorphism `A ⟶ A'`, which has an `A`-linear left inverse.  Hence the unit has a left inverse.

## Main results

* `FourierMukai.DirectImageLocalization.isSplitMono_structureUnit_of_finite_of_faithfullyFlat`: the
  unit of a finite flat surjective morphism has a left inverse.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Section 5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 05CK and 058L.

## Tags

finite flat morphism, derived direct image, unit, split
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform
  FourierMukai.IntegralTransform.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U' U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

omit [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] in
/-- Let `A ⟶ A'` be the homomorphism of rings of a morphism of affine schemes.  If it has an
`A`-linear left inverse, then so does the unit `A ⟶ A' ⊗ᴸ A` in the derived category of `A`. -/
private theorem isSplitMono_derivedExtendRestrictScalarsAdj_unit_app
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      ∃ ρ : Γ((toScheme B S hS).obj U', ⊤) →ₗ[Γ((toScheme B S hS).obj U, ⊤)]
        Γ((toScheme B S hS).obj U, ⊤), ρ ∘ₗ Algebra.linearMap _ _ = LinearMap.id) :
    IsSplitMono ((Affine.derivedExtendRestrictScalarsAdj g).unit.app
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U, ⊤)))) := by
  let φ := (representedAffineCommRingCatHom B S hS g).hom
  let := φ.toAlgebra
  obtain ⟨ρ, hρ⟩ := h
  let A := ModuleCat.of Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U, ⊤)
  let A' := ModuleCat.of Γ((toScheme B S hS).obj U', ⊤) Γ((toScheme B S hS).obj U', ⊤)
  let v : A ⟶ (ModuleCat.restrictScalars φ).obj A' := ModuleCat.ofHom (Algebra.linearMap _ _)
  have : IsSplitMono v := .mk' ⟨ModuleCat.ofHom ρ, ModuleCat.hom_ext hρ⟩
  let w : (DerivedCategory.singleFunctor _ 0).obj A ⟶
      (Affine.derivedRestrictScalars g).obj ((DerivedCategory.singleFunctor _ 0).obj A') :=
    (DerivedCategory.singleFunctor _ 0).map v ≫
      ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0).inv.app A'
  have : IsSplitMono w :=
    have : IsSplitMono ((DerivedCategory.singleFunctor _ 0).map v) := inferInstance
    this.comp (.mk' ⟨_, Iso.inv_hom_id_app
      ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0) A'⟩)
  exact Adjunction.isSplitMono_unit_app_of_isSplitMono _
    (Y := (DerivedCategory.singleFunctor _ 0).obj A') w

/-- The unit of `Lg^* ⊣ Rg_*` at the complex of sheaves of a complex of modules `M` has a left
inverse if the unit of the extension of scalars has one at `M`. -/
private theorem isSplitMono_pullPushAdj_unit_app_derivedAssociated
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))}
    (h : IsSplitMono ((Affine.derivedExtendRestrictScalarsAdj g).unit.app M)) :
    IsSplitMono ((pullPushAdj (schemeSpaceMap g)).unit.app
      ((Affine.derivedAssociated U).obj M)) := by
  let θ := (push (schemeSpaceMap g)).mapIso ((Affine.derivedAssociatedPullIso g).app M)
  rw [(Iso.eq_comp_inv θ).2
    ((Affine.isIso_derivedAssociatedPushMap_and_unit_and_counit g).2.1 M).symm]
  let κ := (asIso (Affine.derivedAssociatedPushMap g)).app ((Affine.derivedExtendScalars g).obj M)
  have : IsSplitMono ((Affine.derivedAssociated U).map
      ((Affine.derivedExtendRestrictScalarsAdj g).unit.app M)) := inferInstance
  exact (this.comp (.mk' ⟨κ.inv, κ.hom_inv_id⟩)).comp (.mk' ⟨θ.hom, θ.inv_hom_id⟩)

/-- Let `g : Spec A' ⟶ Spec A` be a morphism of affine schemes such that the homomorphism of
`A`-modules `A ⟶ A'` has a left inverse.  Then the unit `𝒪 ⟶ Rg_*𝒪` has a left inverse. -/
theorem isSplitMono_structureUnit_of_exists_comp_linearMap_eq_id
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      ∃ ρ : Γ((toScheme B S hS).obj U', ⊤) →ₗ[Γ((toScheme B S hS).obj U, ⊤)]
        Γ((toScheme B S hS).obj U, ⊤), ρ ∘ₗ Algebra.linearMap _ _ = LinearMap.id) :
    IsSplitMono (structureUnit (schemeSpaceMap g)) := by
  let i := representedAffineDerivedAssociatedSingleUnitIso B S hS U 0
  have h₄ : IsSplitMono ((pullPushAdj (schemeSpaceMap g)).unit.app
      (structureObj (Affine.space U))) :=
    have := isSplitMono_pullPushAdj_unit_app_derivedAssociated g
      (isSplitMono_derivedExtendRestrictScalarsAdj_unit_app g h)
    NatTrans.isSplitMono_app_of_iso (X := (Affine.derivedAssociated U).obj _) _ i
  exact h₄.comp (.mk' ⟨_, ((push (schemeSpaceMap g)).mapIso
    (pullStructureIso (schemeSpaceMap g))).hom_inv_id⟩)

/-- Let `g : X' ⟶ X` be a finite flat surjective morphism of affine schemes, with `X` Noetherian.
Then the unit `𝒪_X ⟶ Rg_*𝒪_{X'}` has a left inverse. -/
theorem isSplitMono_structureUnit_of_finite_of_faithfullyFlat
    [IsLocallyNoetherian ((toScheme B S hS).obj U)] [IsFinite ((toScheme B S hS).map g)]
    [Flat ((toScheme B S hS).map g)] [Surjective ((toScheme B S hS).map g)] :
    IsSplitMono (structureUnit (schemeSpaceMap g)) := by
  have h₁ : (representedAffineCommRingCatHom B S hS g).hom.Finite := Scheme.Hom.finite_appTop _
  have h₂ : (representedAffineCommRingCatHom B S hS g).hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).1 ⟨inferInstance, inferInstance⟩
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  have : Module.Finite Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U', ⊤) := h₁
  have : Module.FaithfullyFlat Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U', ⊤) := h₂
  have : IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  exact isSplitMono_structureUnit_of_exists_comp_linearMap_eq_id g
    (Module.FaithfullyFlat.exists_comp_linearMap_eq_id _ _)

end FourierMukai.DirectImageLocalization
