/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Functor.BifunctorTransform
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.DerivedFunctors
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules

/-!
# Integral transforms on the derived categories of modules on schemes

For morphisms `p₁ : Y ⟶ X₁` and `p₂ : Y ⟶ X₂` of schemes, the bifunctor
$(N, K) \mapsto \mathbf R(p_1)_*(K \otimes^{\mathbf L} \mathbf L(p_2)^* N)$ on the derived
categories of all modules, and its invariance under an isomorphism `e : Y ≅ Y'` over `X₁` and
`X₂`: the transform of `N` with kernel $\mathbf Le^*K$ is the transform with kernel `K`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedIntegralTransform`: the bifunctor.
* `AlgebraicGeometry.Scheme.Modules.derivedIntegralTransformIso`: the invariance.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedIntegralTransformIso_naturality`: naturality in `N`.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {X₁ X₂ Y Y' : Scheme.{u}}

/-- The integral transform $(N, K) \mapsto \mathbf R(p_1)_*(K \otimes^{\mathbf L}
\mathbf L(p_2)^* N)$ along morphisms `p₁ : Y ⟶ X₁` and `p₂ : Y ⟶ X₂` of schemes. -/
def derivedIntegralTransform (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂) :
    DerivedCategory (Sheaves X₂) ⥤ DerivedCategory (Sheaves Y) ⥤ DerivedCategory (Sheaves X₁) :=
  Functor.bifunctorTransform (derivedPullback p₂) (derivedTensor Y) (derivedPushforward p₁)

instance instCommShiftDerivedIntegralTransformObj (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂)
    (N : DerivedCategory (Sheaves X₂)) :
    ((derivedIntegralTransform p₁ p₂).obj N).CommShift ℤ :=
  inferInstanceAs (((derivedTensor Y).flip.obj ((derivedPullback p₂).obj N) ⋙
    derivedPushforward p₁).CommShift ℤ)

section Iso

variable (e : Y ⟶ Y') [IsIso e] {p₁ : Y ⟶ X₁} {p₂ : Y ⟶ X₂} {q₁ : Y' ⟶ X₁} {q₂ : Y' ⟶ X₂}
  (w₁ : e ≫ q₁ = p₁) (w₂ : e ≫ q₂ = p₂)

/-- For an isomorphism `e` with `e ≫ q₁ = p₁`, the isomorphism
$\mathbf R(q_1)_*K \cong \mathbf R(p_1)_*\mathbf Le^*K$. -/
def derivedPushforwardIsoPullback :
    derivedPushforward q₁ ≅ derivedPullback e ⋙ derivedPushforward p₁ :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (derivedUnitIso e) _ ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (derivedPushforwardFactorIso e q₁ p₁ w₁)

instance instCommShiftDerivedPushforwardIsoPullbackHom :
    NatTrans.CommShift (derivedPushforwardIsoPullback e w₁).hom ℤ := by
  dsimp only [derivedPushforwardIsoPullback, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  infer_instance

/-- For an isomorphism `e : Y ⟶ Y'` over `X₁` and `X₂`, the transform of `N` with kernel `K` on
`Y'` is the transform of `N` with kernel $\mathbf Le^*K$ on `Y`, naturally in `K`. -/
def derivedIntegralTransformIso (N : DerivedCategory (Sheaves X₂)) :
    (derivedIntegralTransform q₁ q₂).obj N ≅
      derivedPullback e ⋙ (derivedIntegralTransform p₁ p₂).obj N :=
  Functor.bifunctorTransformIso (derivedPushforwardIsoPullback e w₁) (derivedPullbackTensorIso e)
    (derivedPullbackFactorIso e q₂ p₂ w₂) N

instance instCommShiftDerivedIntegralTransformIsoHom (N : DerivedCategory (Sheaves X₂)) :
    NatTrans.CommShift (derivedIntegralTransformIso e w₁ w₂ N).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerLeft ((derivedTensor Y').flip.obj ((derivedPullback q₂).obj N))
        (derivedPushforwardIsoPullback e w₁).hom ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight ((derivedPullbackTensorIso e ((derivedPullback q₂).obj N)).hom ≫
          Functor.whiskerLeft (derivedPullback e) ((derivedTensor Y).flip.map
            ((derivedPullbackFactorIso e q₂ p₂ w₂).hom.app N))) (derivedPushforward p₁) ≫
          (Functor.associator _ _ _).hom) ℤ)

/-- The isomorphism `derivedIntegralTransformIso` is natural in `N`. -/
lemma derivedIntegralTransformIso_naturality {N N' : DerivedCategory (Sheaves X₂)} (g : N ⟶ N') :
    (derivedIntegralTransform q₁ q₂).map g ≫ (derivedIntegralTransformIso e w₁ w₂ N').hom =
      (derivedIntegralTransformIso e w₁ w₂ N).hom ≫ Functor.whiskerLeft (derivedPullback e)
        ((derivedIntegralTransform p₁ p₂).map g) :=
  Functor.bifunctorTransformIso_naturality _ _ _ (derivedPullbackTensorIso_naturality e) g

end Iso

end AlgebraicGeometry.Scheme.Modules
