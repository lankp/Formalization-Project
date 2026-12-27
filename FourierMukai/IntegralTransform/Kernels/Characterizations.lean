/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.IntegralTransform.Kernels.Defs

/-!
# Characterizing lemmas for the convolution and the structure maps

Lemmas on the definitions of `FourierMukai/IntegralTransform/Kernels/Defs.lean`: the values of the
convolution of two kernels and of the maps `𝒪_Y ⟶ Rg_*𝒪_X` and `𝒪_Y ⟶ g_*𝒪_X`.  Other files use
them, and not the bodies of the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Triple

variable {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (f₃ : Y₃ ⟶ S')

/-- The convolution is the direct image of `Lp₁₂^*K₁ ⊗^L Lp₂₃^*K₂` along `p₁₃`. -/
theorem convolution_eq (K₁ : D B S hS (pullback f₁ f₂)) (K₂ : D B S hS (pullback f₂ f₃)) :
    convolution f₁ f₂ f₃ K₁ K₂ = (push (p₁₃ f₁ f₂ f₃)).obj (convMiddle f₁ f₂ f₃ K₁ K₂) :=
  rfl

end Triple

end FourierMukai.IntegralTransform

namespace FourierMukai.IntegralTransform.Elliptic

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section StructureMap

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- `𝒪_Y ⟶ Rg_*𝒪_X` as the unit of `Lg^* ⊣ Rg_*` followed by `Lg^*𝒪_Y ≅ 𝒪_X`. -/
theorem structureUnit_eq : structureUnit g =
    (pullPushAdj g).unit.app (structureObj Y) ≫ (push g).map (pullStructureIso g).hom :=
  rfl

/-- `𝒪_Y ⟶ g_*𝒪_X` in terms of AxiomMath's `RingedToposHom.unitStructureMap`. -/
theorem structureMap_eq : structureMap g =
    RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g) ≫
      (pushforwardModulesIsoModulePushforward B S hS g).hom.app _ :=
  rfl

end StructureMap

end FourierMukai.IntegralTransform.Elliptic
