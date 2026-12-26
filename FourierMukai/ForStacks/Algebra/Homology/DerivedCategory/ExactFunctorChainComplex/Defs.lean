/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorExtendHomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyFactorsh

/-!
# Exact functors and chain complexes in the derived category: definitions

A chain complex is seen in the derived category as a cochain complex in degrees `≤ 0`.

## Main definitions

* `DerivedCategory.homologyExtendIso`: the isomorphism `H⁻ⁿ(K) ≅ Hₙ(K)` for a chain complex `K`.
* `CategoryTheory.Functor.extendToMapDerivedCategory`: the morphism of the derived category
  induced by a morphism of chain complexes `φ : K ⟶ F(L)`, for an exact functor `F`.
-/

@[expose] public section

open CategoryTheory Category Limits DerivedCategory Stacks.DerivedIndexing

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- The cohomology in degree `-n` of a chain complex `K`, seen as an object of the derived
category, is the homology of `K` in degree `n`. -/
def homologyExtendIso (K : ChainComplex C ℕ) (n : ℕ) :
    (homologyFunctor C (-(n : ℤ))).obj (Q.obj (K.extend ComplexShape.embeddingDownNat)) ≅
      K.homology n :=
  (homologyFunctorFactors C (-(n : ℤ))).app _ ≪≫
    K.extendHomologyIso ComplexShape.embeddingDownNat rfl

end DerivedCategory

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {K : ChainComplex C₂ ℕ} {L : ChainComplex C₁ ℕ} (φ : K ⟶ (F.mapHomologicalComplex _).obj L)

/-- The morphism `K ⟶ F(L)` of the derived category induced by a morphism of chain complexes
`φ : K ⟶ F(L)`, for an exact functor `F`. -/
def extendToMapDerivedCategory :
    Q.obj (K.extend ComplexShape.embeddingDownNat) ⟶
      F.mapDerivedCategory.obj (Q.obj (L.extend ComplexShape.embeddingDownNat)) :=
  Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat ≫
      (mapExtendIso F ComplexShape.embeddingDownNat L).hom) ≫
    F.mapDerivedCategoryFactors.inv.app _

end CategoryTheory.Functor
