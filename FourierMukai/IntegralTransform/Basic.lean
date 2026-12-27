/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.IntegralTransform.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits

/-!
# Integral transforms over algebraic spaces

GL26 §2.3 (`sec:prelim_fm_setup`): for algebraic spaces `Y₁`, `Y₂` over the base and a
kernel `K ∈ D(Y₁ ×_S Y₂)`, the integral transform
`Φ_K = Rp₂_*(Lp₁^*(-) ⊗^L K) : D(Y₁) ⥤ D(Y₂)`, where `p₁`, `p₂` are the two projections.

* `fibreProduct Y₁ Y₂` is `Y₁ ×_S Y₂`: AxiomMath's `AlgebraicSpaces.product`, the presheaf
  product (a presheaf on `(Sch/S)_fppf`, so the product is the fibre product over `S`), which
  is a product in `AlgebraicSpaces B S hS` (`AlgebraicSpaces.isLimitBinaryFanProduct`,
  Stacks 02X0).  `proj₁`, `proj₂` are its projections.
* `transform K` is `Φ_K` on all of `D(𝒪)`.
* `transformOver g₁ g₂ K` is the same construction for `Y₁ ×_Z Y₂` along `g₁ : Y₁ ⟶ Z`,
  `g₂ : Y₂ ⟶ Z` (the pullback in `AlgebraicSpaces B S hS`, AxiomMath's `hasPullbacks`), for
  the relative setting of `setup:fm_cube_pullback`.

GL26 considers `Φ_K` on `D_qc`; that `Φ_K` preserves `D_qc` (for `K ∈ D_qc` and `Y₁ ×_S Y₂ → Y₂`
qcqs) follows from Stacks 08F4, 08F5 and 08FA (`FourierMukai/AlgebraicSpace/DqcFunctors/Defs.lean`)
and is not needed for the definition.

Proved here: `Φ_0` is a zero functor (`isZero_transform_of_isZero`).

## References

* [GL26, Section 2.3]
* [Stacks, Tags 02X0, 08F4, 08F5, 08FA]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `(Y₁ ×_S Y₂, p₁, p₂)` is a product in `AlgebraicSpaces B S hS` (Stacks 02X0). -/
def isLimitFibreProduct (Y₁ Y₂ : AlgebraicSpaces B S hS) :
    IsLimit (BinaryFan.mk (proj₁ Y₁ Y₂) (proj₂ Y₁ Y₂)) :=
  AlgebraicSpaces.isLimitBinaryFanProduct B S hS Y₁ Y₂

/-- The transform along `Y₁ ⟵ W ⟶ Y₂`, with legs `p` and `q` and kernel `K`, sends `E` to
`Rq_*(Lp^*E ⊗ᴸ K)`. -/
theorem spanTransform_obj {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) (E : D B S hS Y₁) :
    (spanTransform p q K).obj E = (push q).obj (tensorObj ((pull p).obj E) K) := rfl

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

/-- A span transform with zero kernel sends every object to a zero object. -/
theorem isZero_spanTransform_obj {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁)
    (q : W ⟶ Y₂) {K : D B S hS W} (hK : IsZero K) (E : D B S hS Y₁) :
    IsZero ((spanTransform p q K).obj E) :=
  isZero_push_obj q (isZero_tensorObj_right _ hK)

/-- **`Φ_0 ≅ 0`**: the integral transform with a zero kernel is a zero functor. -/
theorem isZero_transform_of_isZero {Y₁ Y₂ : AlgebraicSpaces B S hS}
    {K : D B S hS (fibreProduct Y₁ Y₂)} (hK : IsZero K) : IsZero (transform K) :=
  Functor.isZero _ fun E ↦ isZero_spanTransform_obj _ _ hK E

/-- The relative integral transform with a zero kernel is a zero functor. -/
theorem isZero_transformOver_of_isZero {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z)
    (g₂ : Y₂ ⟶ Z) {K : D B S hS (pullback g₁ g₂)} (hK : IsZero K) :
    IsZero (transformOver g₁ g₂ K) :=
  Functor.isZero _ fun E ↦ isZero_spanTransform_obj _ _ hK E

end FourierMukai.IntegralTransform
