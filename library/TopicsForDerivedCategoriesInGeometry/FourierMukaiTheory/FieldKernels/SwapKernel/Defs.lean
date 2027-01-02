/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.KernelBifunctors.Defs

/-!
# The integral transform of the exchanged kernel in both variables

## Main definitions

* `DCAG.FieldKernels.swapKernelFunctor`: the functor $A \mapsto \mathbf Ls^*A$.
* `DCAG.FieldKernels.reverseTransformBifunctor`: the functor
  $(B, A) \mapsto \mathbf R(p_1)_*(\mathbf Lp_2^*B \otimes^{\mathbf L} A)$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward derivedTensor)
open AlgebraicGeometry CategoryTheory Limits

universe u

namespace DCAG.FieldKernels

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

/-- The functor $A \mapsto \mathbf Ls^*A$ on the complexes with quasi-coherent cohomology. -/
def swapKernelFunctor : QuasicoherentDerivedCategory (pullback f₁ f₂) ⥤
    QuasicoherentDerivedCategory (pullback f₂ f₁) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback (pullbackSymmetry f₂ f₁).hom)
    fun A ↦ isQCohAll_derivedPullback _ A.property

variable [QuasiCompact f₂] [QuasiSeparated f₂]

/-- The functor $(B, A) \mapsto \mathbf R(p_1)_*(\mathbf Lp_2^*B \otimes^{\mathbf L} A)$ on the
complexes with quasi-coherent cohomology. -/
def reverseTransformBifunctor : QuasicoherentDerivedCategory Y₂ ⥤
    QuasicoherentDerivedCategory (pullback f₁ f₂) ⥤ QuasicoherentDerivedCategory Y₁ :=
  ObjectProperty.bifunctorOfMap
    (fun M A ↦ ⟨(derivedPushforward (pullback.fst f₁ f₂)).obj
      (((derivedTensor (pullback f₁ f₂)).flip.obj A.obj).obj
        ((derivedPullback (pullback.snd f₁ f₂)).obj M.obj)),
      isQuasicoherent_derivedPushforward _
        ⟨_, isQCohAll_derivedTensor (isQCohAll_derivedPullback _ M.property) A.property⟩⟩)
    (fun m u ↦ (derivedPushforward (pullback.fst f₁ f₂)).map
      (dtenMap ((derivedPullback (pullback.snd f₁ f₂)).map m) u))
    (fun M A ↦ (congrArg (derivedPushforward (pullback.fst f₁ f₂)).map
      ((congrArg (dtenMap · (𝟙 A.obj))
      ((derivedPullback (pullback.snd f₁ f₂)).map_id M.obj)).trans (dtenMap_id _ _))).trans
        ((derivedPushforward (pullback.fst f₁ f₂)).map_id _))
    (fun m n u v ↦ (congrArg (derivedPushforward (pullback.fst f₁ f₂)).map
      ((congrArg (dtenMap · (u ≫ v))
      ((derivedPullback (pullback.snd f₁ f₂)).map_comp m n)).trans (dtenMap_comp _ _ _ _))).trans
        ((derivedPushforward (pullback.fst f₁ f₂)).map_comp _ _))

end DCAG.FieldKernels
