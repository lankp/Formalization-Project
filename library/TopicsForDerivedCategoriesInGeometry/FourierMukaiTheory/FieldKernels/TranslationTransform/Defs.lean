/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.Translation.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs

/-!
# Translations transported by a Fourier–Mukai equivalence

## Main definitions

* `DCAG.FieldKernels.translationTransform`: the functor $\Theta_\lambda$.
* `DCAG.FieldKernels.translateHom`: the translation by a rational point, as a morphism of
  schemes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open DCAG.CategoricalPreliminaries AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]

/-- The automorphism $\mu_\lambda$ of the scheme $Y_1$ given by a rational point $\lambda$. -/
abbrev translateHom (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) : Y₁ ⟶ Y₁ :=
  (ModObj.translate (Over.mk f₁) l).left

variable [AlgebraicGeometry.IsNoetherian Y₁]
  [AlgebraicGeometry.IsNoetherian Y₂]

/-- **Notation 5.12 (the functor)** (`not:group`).

Source statement: "For a closed point $\lambda$ of $G$, we set $\Theta_\lambda := \Phi_E \circ
\mathbf{R}(\mu_{1,\lambda})_\ast \circ \Phi_{\mathbf{L}s^\ast E^r}\colon
D^b_{\operatorname{coh}}(Y_2) \to D^b_{\operatorname{coh}}(Y_2)$."

The functor $\Theta_\lambda = \Phi_E \circ \mathbf{R}(\mu_\lambda)_* \circ
\Phi_{\mathbf{L}s^*E^r}$ of a rational point $\lambda$ of $G$.  It is defined on $D(Y_2)$; that it
restricts to $D^b_{\operatorname{coh}}(Y_2)$ is part of `isEquivalenceOn_translationTransform`. -/
@[paper Lan26n "not:group" "(the functor)"]
def translationTransform (E : DerivedCategory (pullback f₁ f₂).Modules)
    (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    DerivedCategory Y₂.Modules ⥤ DerivedCategory Y₂.Modules :=
  fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙
    derivedPushforward (translateHom f₁ l) ⋙
    fourierMukai f₁ f₂ E

end DCAG.FieldKernels
