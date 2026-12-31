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

open AlgebraicGeometry CategoryTheory Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

/-- The functor $A \mapsto \mathbf Ls^*A$ on the complexes with quasi-coherent cohomology. -/
def swapKernelFunctor : QuasicoherentDerivedCategory (pullback f₁ f₂) ⥤
    QuasicoherentDerivedCategory (pullback f₂ f₁) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ dpull (pullbackSymmetry f₂ f₁).hom)
    fun A ↦ isQCohAll_dpull _ A.property

variable [QuasiCompact f₂] [QuasiSeparated f₂]

/-- The functor $(B, A) \mapsto \mathbf R(p_1)_*(\mathbf Lp_2^*B \otimes^{\mathbf L} A)$ on the
complexes with quasi-coherent cohomology. -/
def reverseTransformBifunctor : QuasicoherentDerivedCategory Y₂ ⥤
    QuasicoherentDerivedCategory (pullback f₁ f₂) ⥤ QuasicoherentDerivedCategory Y₁ :=
  ObjectProperty.bifunctorOfMap
    (fun M A ↦ ⟨(dpush (pullback.fst f₁ f₂)).obj
      ((dtenR (pullback f₁ f₂) A.obj).obj ((dpull (pullback.snd f₁ f₂)).obj M.obj)),
      isQuasicoherent_derivedPushforward_affineLocal _
        ⟨_, isQCohAll_dtenR (isQCohAll_dpull _ M.property) A.property⟩⟩)
    (fun m u ↦ (dpush (pullback.fst f₁ f₂)).map (dtenMap ((dpull (pullback.snd f₁ f₂)).map m) u))
    (fun M A ↦ (congrArg (dpush (pullback.fst f₁ f₂)).map ((congrArg (dtenMap · (𝟙 A.obj))
      ((dpull (pullback.snd f₁ f₂)).map_id M.obj)).trans (dtenMap_id _ _))).trans
        ((dpush (pullback.fst f₁ f₂)).map_id _))
    (fun m n u v ↦ (congrArg (dpush (pullback.fst f₁ f₂)).map ((congrArg (dtenMap · (u ≫ v))
      ((dpull (pullback.snd f₁ f₂)).map_comp m n)).trans (dtenMap_comp _ _ _ _))).trans
        ((dpush (pullback.fst f₁ f₂)).map_comp _ _))

end DCAG.FieldKernels
