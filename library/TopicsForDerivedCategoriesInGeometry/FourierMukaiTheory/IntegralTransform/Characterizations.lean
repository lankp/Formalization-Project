/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs

/-!
# Characterizing lemmas for integral transforms

Lemmas on the definitions of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/Defs.lean`: the
values of the functor
of a span, of the map of fibre products under base change and of the fibre transform.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The functor of a span is the composite of `Lp^*`, `- ⊗^L K` and `Rq_*`. -/
theorem spanTransform_eq {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) : spanTransform p q K = pull p ⋙ (tensor W).flip.obj K ⋙ push q :=
  rfl

/-- The transform along `Y₁ ⟵ W ⟶ Y₂`, with legs `p` and `q` and kernel `K`, sends `E` to
`Rq_*(Lp^*E ⊗ᴸ K)`. -/
theorem spanTransform_obj {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) (E : D B S hS Y₁) :
    (spanTransform p q K).obj E = (push q).obj (tensorObj ((pull p).obj E) K) := rfl

/-- The integral transform with kernel `K` on `Y₁ ×_S Y₂` is the transform along the two
projections. -/
theorem transform_eq {Y₁ Y₂ : AlgebraicSpaces B S hS} (K : D B S hS (fibreProduct Y₁ Y₂)) :
    transform K = spanTransform (proj₁ Y₁ Y₂) (proj₂ Y₁ Y₂) K :=
  rfl

/-- At each object the isomorphism from `spanTransform p q K` to the composite of its three functors
is the identity. -/
@[simp]
theorem spanTransformIsoComp_hom_app {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) (E : D B S hS Y₁) :
    (spanTransformIsoComp p q K).hom.app E = 𝟙 ((spanTransform p q K).obj E) := rfl

/-- At each object the isomorphism from the composite of the three functors to `spanTransform p q K`
is the identity. -/
@[simp]
theorem spanTransformIsoComp_inv_app {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) (E : D B S hS Y₁) :
    (spanTransformIsoComp p q K).inv.app E = 𝟙 ((spanTransform p q K).obj E) := rfl

section Statements

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The map of fibre products as Mathlib's `pullback.map`. -/
theorem cubeMap_eq : cubeMap f₁ f₂ t = pullback.map (pullback.snd f₁ t) (pullback.snd f₂ t) f₁ f₂
    (pullback.fst f₁ t) (pullback.fst f₂ t) t pullback.condition.symm pullback.condition.symm :=
  rfl

/-- The base change of the transform with kernel `K` is the transform with the base change of `K` as
kernel. -/
theorem fibreTransform_eq (K : D B S hS (pullback f₁ f₂)) : fibreTransform f₁ f₂ t K =
    transformOver (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  rfl

end Statements

end DCAG.IntegralTransform
