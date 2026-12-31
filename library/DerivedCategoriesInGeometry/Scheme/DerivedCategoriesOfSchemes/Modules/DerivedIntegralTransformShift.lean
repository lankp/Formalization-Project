/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedIntegralTransform
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedProjectionFormula

/-!
# Integral transforms with a fixed kernel, and shifts

For morphisms `p₁ : Y ⟶ X₁` and `p₂ : Y ⟶ X₂` of schemes and a kernel `K` on `Y`, the integral
transform $N \mapsto \mathbf R(p_1)_*(K \otimes^{\mathbf L} \mathbf L(p_2)^* N)$ commutes with the
shifts.  For an isomorphism `e : Y ⟶ Y'` over `X₁` and `X₂` the isomorphism between the transforms
with kernels `K` on `Y'` and $\mathbf Le^*K$ on `Y` commutes with the shifts of `N`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedKernelTransform`: the transform with kernel `K`.
* `AlgebraicGeometry.Scheme.Modules.derivedKernelTransformHom`: the comparison along `e`.
* `AlgebraicGeometry.Scheme.Modules.sectionKernelTransformHom`: for a common section `s` of `p₁` and
  `p₂`, the morphism from the transform with kernel $\mathbf Rs_*\mathcal O$ to the identity.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedKernelTransformHom_app`: it is the isomorphism of
  `AlgebraicGeometry.Scheme.Modules.derivedIntegralTransformIso`.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {X₁ X₂ Y Y' : Scheme.{u}}

/-- The integral transform $N \mapsto \mathbf R(p_1)_*(K \otimes^{\mathbf L} \mathbf L(p_2)^* N)$
with kernel `K`. -/
def derivedKernelTransform (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂) (K : DerivedCategory (Sheaves Y)) :
    DerivedCategory (Sheaves X₂) ⥤ DerivedCategory (Sheaves X₁) :=
  derivedPullback p₂ ⋙ (derivedTensor Y).obj K ⋙ derivedPushforward p₁

instance instCommShiftDerivedKernelTransform (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂)
    (K : DerivedCategory (Sheaves Y)) : (derivedKernelTransform p₁ p₂ K).CommShift ℤ :=
  inferInstanceAs ((derivedPullback p₂ ⋙ (derivedTensor Y).obj K ⋙
    derivedPushforward p₁).CommShift ℤ)

/-- The value at `N` of the integral transform with kernel `K` is the value at `(N, K)` of the
bifunctor $(N, K) \mapsto \mathbf R(p_1)_*(K \otimes^{\mathbf L} \mathbf L(p_2)^* N)$. -/
lemma derivedKernelTransform_obj (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂) (K : DerivedCategory (Sheaves Y))
    (N : DerivedCategory (Sheaves X₂)) :
    (derivedKernelTransform p₁ p₂ K).obj N = ((derivedIntegralTransform p₁ p₂).obj N).obj K :=
  rfl

/-- The morphism of integral transforms induced by a morphism of kernels. -/
def derivedKernelTransformMap (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂) {K K' : DerivedCategory (Sheaves Y)}
    (g : K ⟶ K') : derivedKernelTransform p₁ p₂ K ⟶ derivedKernelTransform p₁ p₂ K' :=
  Functor.whiskerLeft _ (Functor.whiskerRight ((derivedTensor Y).map g) _)

instance instCommShiftDerivedKernelTransformMap (p₁ : Y ⟶ X₁) (p₂ : Y ⟶ X₂)
    {K K' : DerivedCategory (Sheaves Y)} (g : K ⟶ K') :
    NatTrans.CommShift (derivedKernelTransformMap p₁ p₂ g) ℤ := by
  have : NatTrans.CommShift ((derivedTensor Y).map g) ℤ :=
    (instCommShift₂DerivedTensor Y).commShift_map g
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (derivedPullback p₂)
    (Functor.whiskerRight ((derivedTensor Y).map g) (derivedPushforward p₁))) ℤ)

section Iso

variable (e : Y ⟶ Y') [IsIso e] {p₁ : Y ⟶ X₁} {p₂ : Y ⟶ X₂} {q₁ : Y' ⟶ X₁} {q₂ : Y' ⟶ X₂}
  (w₁ : e ≫ q₁ = p₁) (w₂ : e ≫ q₂ = p₂) (K : DerivedCategory (Sheaves Y'))

/-- For an isomorphism `e : Y ⟶ Y'` over `X₁` and `X₂`, the morphism from the transform with kernel
`K` on `Y'` to the transform with kernel $\mathbf Le^*K$ on `Y`. -/
def derivedKernelTransformHom : derivedKernelTransform q₁ q₂ K ⟶
    derivedKernelTransform p₁ p₂ ((derivedPullback e).obj K) :=
  Functor.whiskerLeft (derivedPullback q₂) (Functor.whiskerLeft ((derivedTensor Y').obj K)
      (derivedPushforwardIsoPullback e w₁).hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (derivedPullbackTensorRightHom e K) (derivedPushforward p₁) ≫
          (Functor.associator _ _ _).hom) ≫
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (derivedPullbackFactorIso e q₂ p₂ w₂).hom _

/-- The morphism `derivedKernelTransformHom` commutes with the shifts. -/
instance instCommShiftDerivedKernelTransformHom :
    NatTrans.CommShift (derivedKernelTransformHom e w₁ w₂ K) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerLeft (derivedPullback q₂) (Functor.whiskerLeft ((derivedTensor Y').obj K)
      (derivedPushforwardIsoPullback e w₁).hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (derivedPullbackTensorRightHom e K) (derivedPushforward p₁) ≫
          (Functor.associator _ _ _).hom) ≫
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (derivedPullbackFactorIso e q₂ p₂ w₂).hom
        ((derivedTensor Y).obj ((derivedPullback e).obj K) ⋙ derivedPushforward p₁)) ℤ)

/-- The statement of `derivedKernelTransformHom_app` for functors of arbitrary categories. -/
private lemma kernelTransformHom_app_eq_bifunctorTransformIso {A B C E : Type*} [Category* A]
    [Category* B] [Category* C] [Category* E] {P : A ⥤ B} {P' : A ⥤ C} {T : B ⥤ B ⥤ B}
    {T' : C ⥤ C ⥤ C} {G : B ⥤ E} {F : C ⥤ E} {L : B ⥤ C} (π : G ≅ L ⋙ F)
    (τ : ∀ M, T.flip.obj M ⋙ L ≅ L ⋙ T'.flip.obj (L.obj M)) (ρ : P ⋙ L ≅ P') (K : B)
    (σ : T.obj K ⋙ L ⟶ L ⋙ T'.obj (L.obj K)) (hσ : ∀ M, σ.app M = (τ M).hom.app K) (N : A) :
    (Functor.whiskerLeft P (Functor.whiskerLeft (T.obj K) π.hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight σ F ≫ (Functor.associator _ _ _).hom) ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight ρ.hom (T'.obj (L.obj K) ⋙ F)).app N =
      (Functor.bifunctorTransformIso π τ ρ N).hom.app K := by
  rw [Functor.bifunctorTransformIso_hom_app, ← hσ]
  simp

/-- The morphism `derivedKernelTransformHom` is the isomorphism `derivedIntegralTransformIso`. -/
lemma derivedKernelTransformHom_app (N : DerivedCategory (Sheaves X₂)) :
    (derivedKernelTransformHom e w₁ w₂ K).app N =
      (derivedIntegralTransformIso e w₁ w₂ N).hom.app K :=
  have h : derivedIntegralTransformIso e w₁ w₂ N =
      Functor.bifunctorTransformIso (derivedPushforwardIsoPullback e w₁)
        (derivedPullbackTensorIso e) (derivedPullbackFactorIso e q₂ p₂ w₂) N := rfl
  have h' : derivedKernelTransformHom e w₁ w₂ K =
      Functor.whiskerLeft (derivedPullback q₂) (Functor.whiskerLeft ((derivedTensor Y').obj K)
          (derivedPushforwardIsoPullback e w₁).hom ≫ (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight (derivedPullbackTensorRightHom e K) (derivedPushforward p₁) ≫
              (Functor.associator _ _ _).hom) ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (derivedPullbackFactorIso e q₂ p₂ w₂).hom
            ((derivedTensor Y).obj ((derivedPullback e).obj K) ⋙ derivedPushforward p₁) := rfl
  ((congrArg (fun α : derivedKernelTransform q₁ q₂ K ⟶
      derivedKernelTransform p₁ p₂ ((derivedPullback e).obj K) ↦ α.app N) h').trans
    (kernelTransformHom_app_eq_bifunctorTransformIso (derivedPushforwardIsoPullback e w₁)
      (derivedPullbackTensorIso e) (derivedPullbackFactorIso e q₂ p₂ w₂) K
      (derivedPullbackTensorRightHom e K) (fun _ ↦ rfl) N)).trans
    (congrArg (fun i : (derivedIntegralTransform q₁ q₂).obj N ≅
      derivedPullback e ⋙ (derivedIntegralTransform p₁ p₂).obj N ↦ i.hom.app K) h).symm

end Iso

/-! ### The kernel of a section -/

section Section

variable {X : Scheme.{u}} (s : X ⟶ Y) {p₁ p₂ : Y ⟶ X} (w₁ : s ≫ p₁ = 𝟙 X) (w₂ : s ≫ p₂ = 𝟙 X)

/-- For a common section `s` of `p₁` and `p₂`, the morphism `sectionTransformHom` from the integral
transform with kernel $\mathbf Rs_*\mathcal O_X$ to the identity. -/
def sectionKernelTransformHom :
    derivedKernelTransform p₁ p₂ ((derivedPushforward s).obj (structureSheaf X)) ⟶
      𝟭 (DerivedCategory (Sheaves X)) :=
  sectionTransformHom s w₁ w₂

instance instCommShiftSectionKernelTransformHom :
    NatTrans.CommShift (sectionKernelTransformHom s w₁ w₂) ℤ :=
  instCommShiftSectionTransformHom s w₁ w₂

/-- The morphism `sectionKernelTransformHom` is an isomorphism on complexes with quasi-coherent
cohomology, for `s` quasi-compact and quasi-separated. -/
theorem isIso_sectionKernelTransformHom_app [QuasiCompact s] [QuasiSeparated s]
    (N : DerivedCategory (Sheaves X))
    (hN : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Sheaves X) j).obj N).IsQuasicoherent) :
    IsIso ((sectionKernelTransformHom s w₁ w₂).app N) :=
  isIso_sectionTransformHom_app s w₁ w₂ N hN

end Section

end AlgebraicGeometry.Scheme.Modules
