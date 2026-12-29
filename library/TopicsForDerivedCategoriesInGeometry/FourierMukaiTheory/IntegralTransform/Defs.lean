/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs

/-!
# The definitions on integral transforms

The vocabulary on integral transforms of the results of [GL26] and [GL26b] stated in `Preprints/`:
the integral transform of a kernel on a product or on a fibre product of algebraic spaces, and its
base change.  It holds definitions only; their API is in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/Basic.lean`
and `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`, which
import this file.

## Main definitions

* `DCAG.IntegralTransform.fibreProduct`, `DCAG.IntegralTransform.proj₁`,
  `DCAG.IntegralTransform.proj₂`: the product of two algebraic spaces over the base scheme,
  with its projections.
* `DCAG.IntegralTransform.spanTransform`, `DCAG.IntegralTransform.transform`,
  `DCAG.IntegralTransform.transformOver`: the functor `Rq_*(Lp^*(-) ⊗^L K)` for a span, for
  the product and for a fibre product.
* `DCAG.IntegralTransform.cubeMap`, `DCAG.IntegralTransform.baseChangeKernel`,
  `DCAG.IntegralTransform.fibreTransform`: the kernel and the transform after a base change.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `Y₁ ×_S Y₂` (GL26 §2.3): AxiomMath's product of algebraic spaces over `S`.  An abbreviation: it
is the notation of the statements for AxiomMath's product. -/
abbrev fibreProduct (Y₁ Y₂ : AlgebraicSpaces B S hS) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.product B S hS Y₁ Y₂

/-- The first projection `p₁ : Y₁ ×_S Y₂ ⟶ Y₁`. -/
def proj₁ (Y₁ Y₂ : AlgebraicSpaces B S hS) : fibreProduct Y₁ Y₂ ⟶ Y₁ :=
  ObjectProperty.homMk (prod.fst : Y₁.obj ⨯ Y₂.obj ⟶ Y₁.obj)

/-- The second projection `p₂ : Y₁ ×_S Y₂ ⟶ Y₂`. -/
def proj₂ (Y₁ Y₂ : AlgebraicSpaces B S hS) : fibreProduct Y₁ Y₂ ⟶ Y₂ :=
  ObjectProperty.homMk (prod.snd : Y₁.obj ⨯ Y₂.obj ⟶ Y₂.obj)

/-- The functor `E ↦ Rq_*(Lp^*E ⊗^L K)` for a span `Y₁ ←p− W −q→ Y₂` and `K ∈ D(W)`. -/
def spanTransform {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) : D B S hS Y₁ ⥤ D B S hS Y₂ :=
  pull p ⋙ (tensor W).flip.obj K ⋙ push q

/-- `spanTransform p q K` is the composite of `Lp^*`, `- ⊗^L K` and `Rq_*`. Structure on the three
functors is carried to the transform along this isomorphism. -/
def spanTransformIsoComp {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) : spanTransform p q K ≅ pull p ⋙ (tensor W).flip.obj K ⋙ push q :=
  Iso.refl _

/-- **The integral transform** `Φ_K = Rp₂_*(Lp₁^*(-) ⊗^L K) : D(Y₁) ⥤ D(Y₂)` with kernel
`K ∈ D(Y₁ ×_S Y₂)` (GL26 §2.3, `sec:prelim_fm_setup`). -/
def transform {Y₁ Y₂ : AlgebraicSpaces B S hS} (K : D B S hS (fibreProduct Y₁ Y₂)) :
    D B S hS Y₁ ⥤ D B S hS Y₂ :=
  spanTransform (proj₁ Y₁ Y₂) (proj₂ Y₁ Y₂) K

/-- The integral transform relative to a base space `Z`: kernel on the fibre product
`Y₁ ×_Z Y₂` (pullback in `AlgebraicSpaces B S hS`) of `g₁ : Y₁ ⟶ Z` and `g₂ : Y₂ ⟶ Z`.  An
abbreviation: it is the transform of the span of the two projections of `Y₁ ×_Z Y₂`, and what holds
for `spanTransform` applies to it. -/
abbrev transformOver {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)
    (K : D B S hS (pullback g₁ g₂)) : D B S hS Y₁ ⥤ D B S hS Y₂ :=
  spanTransform (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) K

section Statements

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The morphism `t' : (Y₁ ×_{S'} T) ×_T (Y₂ ×_{S'} T) ⟶ Y₁ ×_{S'} Y₂` of the cube of
Setup 2.20 (`setup:fm_cube_pullback`), induced by `t₁ = pullback.fst f₁ t`,
`t₂ = pullback.fst f₂ t` and `t`.  GL26 writes its source `Y₁ ×_S Y₂ ×_S T`. -/
def cubeMap :
    pullback (pullback.snd f₁ t) (pullback.snd f₂ t) ⟶ pullback f₁ f₂ :=
  pullback.map (pullback.snd f₁ t) (pullback.snd f₂ t) f₁ f₂ (pullback.fst f₁ t)
    (pullback.fst f₂ t) t pullback.condition.symm pullback.condition.symm

/-- **The base-changed kernel** `L(t')^*K ∈ D(Y₁ ×_{S'} Y₂ ×_{S'} T)` (GL26 §2.3).  An
abbreviation: it is the pullback of `K` along `cubeMap`, and what holds for a pullback applies to
it. -/
abbrev baseChangeKernel (K : D B S hS (pullback f₁ f₂)) :
    D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
  (pull (cubeMap f₁ f₂ t)).obj K

/-- **The fibre transform** `Φ_{L(t')^*K} : D(Y₁ ×_{S'} T) ⥤ D(Y₂ ×_{S'} T)`, the integral
transform over `T` of the base-changed kernel, along `g_i = pullback.snd f_i t`
(GL26 §2.3; for `t` a representative of a point, the *fibre* of `Φ_K` at `t`). -/
def fibreTransform (K : D B S hS (pullback f₁ f₂)) :
    D B S hS (pullback f₁ t) ⥤ D B S hS (pullback f₂ t) :=
  transformOver (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)

end Statements

end DCAG.IntegralTransform
