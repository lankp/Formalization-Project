/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Basic

/-!
# Transport of span transforms along an isomorphism

For an isomorphism `e : W' ⟶ W` of algebraic spaces, a span `Y₁ ←p− W −q→ Y₂` and `K ∈ D(𝒪_W)`,
the span transform of `(e ≫ p, e ≫ q, Le^*K)` is isomorphic to that of `(p, q, K)`.  The case
`e : Y₂ ×_S Y₁ ≅ Y₁ ×_S Y₂` (the symmetry of the fibre product) identifies
`Rp₁_*(Lp₂^*(-) ⊗^L K) : D(Y₂) ⥤ D(Y₁)` with the integral transform `Φ_{σ^*K}` over `S` from `Y₂`
to `Y₁`.

## Main definitions

* `pullPushIsoOfIsIso`: `Re_* ∘ Le^* ≅ id` for an isomorphism `e`.
* `spanTransformPullIso`: the span transform of `(e ≫ p, e ≫ q, Le^*K)` is that of `(p, q, K)`.
* `spanTransformIsoTransformOverSymm`: `Φ_{σ^*K} ≅ Rp₁_*(Lp₂^*(-) ⊗^L K)` for
  `σ : Y₂ ×_S Y₁ ≅ Y₁ ×_S Y₂`.

## References

* [Stacks, Tags 07A4, 0D6D]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Iso

variable {W' W : AlgebraicSpaces B S hS} (e : W' ⟶ W) [IsIso e]

/-- For an isomorphism `e`, `Le^*` is an equivalence with inverse `L(e⁻¹)^*` (Stacks 0D6D). -/
def pullEquivOfIsIso : D B S hS W ≌ D B S hS W' :=
  CategoryTheory.Equivalence.mk (pull e) (pull (inv e))
    (((DerivedPullbackComposition.canonical B S hS).idIso W).symm ≪≫
      eqToIso (by rw [IsIso.inv_hom_id]) ≪≫
      BaseChange.pullComp B S hS (inv e) e)
    ((BaseChange.pullComp B S hS e (inv e)).symm ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫
      (DerivedPullbackComposition.canonical B S hS).idIso W')

/-- For an isomorphism `e`, the unit of `Le^* ⊣ Re_*` is invertible: `Le^*` is fully faithful. -/
instance instIsIsoUnitPullPushAdj : IsIso (pullPushAdj e).unit := by
  have hff : (pull e).FullyFaithful := (pullEquivOfIsIso e).fullyFaithfulFunctor
  have := hff.full
  have := hff.faithful
  exact (pullPushAdj e).unit_isIso_of_L_fully_faithful

/-- **`Re_* ∘ Le^* ≅ id`** for an isomorphism `e`: the inverse of the unit of `Le^* ⊣ Re_*`. -/
def pullPushIsoOfIsIso : pull e ⋙ push e ≅ 𝟭 (D B S hS W) :=
  (asIso (pullPushAdj e).unit).symm

/-- `Le^*(- ⊗^L K) ≅ Le^*(-) ⊗^L Le^*K` as functors in the first variable (Stacks 07A4). -/
def pullTensorRightIso (K : D B S hS W) :
    (tensor W).flip.obj K ⋙ pull e ≅ pull e ⋙ (tensor W').flip.obj ((pull e).obj K) :=
  NatIso.ofComponents (fun E ↦ (smallEtaleDerivedPullbackTensorIso e).app (E, K)) fun {E E'} φ ↦ by
    simpa using (smallEtaleDerivedPullbackTensorIso e).hom.naturality
      ((φ, 𝟙 K) : ((E, K) : D B S hS W × D B S hS W) ⟶ (E', K))

/-- **Transport of a span transform along an isomorphism**: for `e : W' ⟶ W` an isomorphism,
`R(e ≫ q)_*(L(e ≫ p)^*(-) ⊗^L Le^*K) ≅ Rq_*(Lp^*(-) ⊗^L K)` (Stacks 0D6D, 07A4). -/
def spanTransformPullIso {Y₁ Y₂ : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) :
    spanTransform (e ≫ p) (e ≫ q) ((pull e).obj K) ≅ spanTransform p q K :=
  Functor.isoWhiskerRight (BaseChange.pullComp B S hS e p) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pull p) ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (pullTensorRightIso e K).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft ((tensor W).flip.obj K)
        (Functor.isoWhiskerLeft (pull e) ((BaseChange.pullPseudofunctor B S hS).pushComp e q) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullPushIsoOfIsIso e) _ ≪≫
          Functor.leftUnitor _)) ≪≫
    (Functor.associator _ _ _).symm

end Iso

/-- **The symmetric integral transform**: for `f_i : Y_i ⟶ S'` and `K ∈ D(Y₁ ×_{S'} Y₂)`,
`Rp₁_*(Lp₂^*(-) ⊗^L K) : D(Y₂) ⥤ D(Y₁)` is the integral transform over `S'` from `Y₂` to `Y₁`
with kernel `σ^*K`, `σ : Y₂ ×_{S'} Y₁ ≅ Y₁ ×_{S'} Y₂` the symmetry of the fibre product. -/
def spanTransformIsoTransformOverSymm {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (K : D B S hS (pullback f₁ f₂)) :
    transformOver f₂ f₁ ((pull (pullbackSymmetry f₂ f₁).hom).obj K) ≅
      spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) K :=
  eqToIso (by
    rw [transformOver, pullbackSymmetry_hom_comp_fst f₂ f₁, pullbackSymmetry_hom_comp_snd f₂ f₁]) ≪≫
    spanTransformPullIso (pullbackSymmetry f₂ f₁).hom (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) K

end DCAG.IntegralTransform
