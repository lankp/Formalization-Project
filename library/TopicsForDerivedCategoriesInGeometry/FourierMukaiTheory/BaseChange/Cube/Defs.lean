/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackCompAssoc
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs

/-!
# The base change morphisms of integral transforms

Let the integral transform $\Phi_K$ of a kernel `K` on a span be compared with that of its pullback
$\mathbf{L}(t')^*K$ on the span after a base change `t`.  This file defines the comparison morphisms
$\alpha^K : \mathbf{L}t_2^* \circ \Phi_K \to \Phi_{\mathbf{L}(t')^*K} \circ \mathbf{L}t_1^*$ and
$\beta^K : \Phi_K \circ \mathbf{R}(t_1)_* \to \mathbf{R}(t_2)_* \circ \Phi_{\mathbf{L}(t')^*K}$
([GL26, Lemmas 6.11 and 10.1]) at an object, as composites of AxiomMath's base change map,
projection formula map and composition isomorphisms.  It holds definitions only.  The comparison
with the 2-cells `FMCube.alpha` and
`FMCube.beta` is in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/CubeComponents.lean`.

## Main definitions

* `DCAG.BaseChange.transformPullMap`: the morphism $\alpha^K_E$.
* `DCAG.BaseChange.transformPushMap`: the morphism $\beta^K_E$.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W W' Y₁ Y₁' Y₂ Y₂' : AlgebraicSpaces B S hS} {p₁ : W ⟶ Y₁} {p₂ : W ⟶ Y₂} {q₁ : W' ⟶ Y₁'}
  {q₂ : W' ⟶ Y₂'} {t' : W' ⟶ W} {t₁ : Y₁' ⟶ Y₁} {t₂ : Y₂' ⟶ Y₂}
  (h₁ : t' ≫ p₁ = q₁ ≫ t₁) (h₂ : t' ≫ p₂ = q₂ ≫ t₂)

/-- **The morphism $\alpha^K_E$** of [GL26, Lemma 6.11], for a kernel `K` on `W`, commutative
squares `t' ≫ p₁ = q₁ ≫ t₁`, `t' ≫ p₂ = q₂ ≫ t₂` and `E` in $D(\mathcal{O}_{Y_1})$: the composite
$$\mathbf{L}t_2^*\mathbf{R}(p_2)_*(\mathbf{L}p_1^*E \otimes^{\mathbf{L}} K) \to
\mathbf{R}(q_2)_*\mathbf{L}(t')^*(\mathbf{L}p_1^*E \otimes^{\mathbf{L}} K) \to
\mathbf{R}(q_2)_*(\mathbf{L}(t')^*\mathbf{L}p_1^*E \otimes^{\mathbf{L}} \mathbf{L}(t')^*K) \to
\mathbf{R}(q_2)_*(\mathbf{L}q_1^*\mathbf{L}t_1^*E \otimes^{\mathbf{L}} \mathbf{L}(t')^*K)$$
of the base change map, the monoidality of $\mathbf{L}(t')^*$ and the
composition isomorphisms of derived pullbacks. -/
def transformPullMap (K : D B S hS W) (E : D B S hS Y₁) :
    (pull t₂).obj ((spanTransform p₁ p₂ K).obj E) ⟶
      (spanTransform q₁ q₂ ((pull t').obj K)).obj ((pull t₁).obj E) :=
  smallEtaleDerivedModuleBaseChangeMap B S hS p₂ t₂ q₂ t' h₂ (tensorObj ((pull p₁).obj E) K) ≫
    (push q₂).map ((smallEtaleDerivedPullbackTensorIso t').hom.app ((pull p₁).obj E, K) ≫
      ((tensor W').map ((smallEtaleDerivedModulePullbackSquareIso B S hS p₁ t₁ q₁ t' h₁).hom.app E ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS q₁ t₁).inv.app E)).app ((pull t').obj K))

/-- **The morphism $\beta^K_E$** of [GL26, Lemma 10.1], for a kernel `K` on `W`, commutative
squares `t' ≫ p₁ = q₁ ≫ t₁`, `t' ≫ p₂ = q₂ ≫ t₂` and `E` in $D(\mathcal{O}_{Y_1'})$: the composite
$$\mathbf{R}(p_2)_*(\mathbf{L}p_1^*\mathbf{R}(t_1)_*E \otimes^{\mathbf{L}} K) \to
\mathbf{R}(p_2)_*(\mathbf{R}t'_*\mathbf{L}q_1^*E \otimes^{\mathbf{L}} K) \to
\mathbf{R}(p_2)_*\mathbf{R}t'_*(\mathbf{L}q_1^*E \otimes^{\mathbf{L}} \mathbf{L}(t')^*K) \to
\mathbf{R}(t_2)_*\mathbf{R}(q_2)_*(\mathbf{L}q_1^*E \otimes^{\mathbf{L}} \mathbf{L}(t')^*K)$$
of the base change map, the projection formula map and the composition
isomorphisms of derived pushforwards (the right adjoints of those of derived pullbacks). -/
def transformPushMap (K : D B S hS W) (E : D B S hS Y₁') :
    (spanTransform p₁ p₂ K).obj ((push t₁).obj E) ⟶
      (push t₂).obj ((spanTransform q₁ q₂ ((pull t').obj K)).obj E) :=
  (push p₂).map
      (((tensor W).map (smallEtaleDerivedModuleBaseChangeMap B S hS t₁ p₁ t' q₁ h₁.symm E)).app K ≫
        smallEtaleProjectionFormulaMap B S hS t' ((pull q₁).obj E) K) ≫
    (smallEtaleDerivedPushforwardCompIsoToposHom B S hS t' p₂ ≪≫
      eqToIso (congrArg (fun f ↦ push f) h₂) ≪≫
        (smallEtaleDerivedPushforwardCompIsoToposHom B S hS q₂ t₂).symm).hom.app
      (tensorObj ((pull q₁).obj E) ((pull t').obj K))

end DCAG.BaseChange
