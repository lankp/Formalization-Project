/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Functor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.StacksAttribute

/-!
# `δ`-functors

A `δ`-functor from an abelian category `𝒜` to a triangulated category `𝒟` is a functor `G : 𝒜 ⥤ 𝒟`
with a natural morphism `δ : G(C) ⟶ G(A)⟦1⟧` for every short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0`,
such that `G(A) ⟶ G(B) ⟶ G(C) ⟶ G(A)⟦1⟧` is a distinguished triangle.

## Main definitions

* `CategoryTheory.Functor.DeltaFunctorStructure`: the structure of a `δ`-functor on a functor.
* `CategoryTheory.Functor.DeltaFunctorStructure.comp`: the composite of a `δ`-functor with an exact
  functor of triangulated categories.

## Implementation notes

The definition asks only for zero morphisms in `𝒜` and for a pretriangulated category `𝒟`.

## References

* [Stacks Project, Tag 0145](https://stacks.math.columbia.edu/tag/0145)
* [Stacks Project, Tag 0150](https://stacks.math.columbia.edu/tag/0150)
* [Stacks Project, Tag 0151](https://stacks.math.columbia.edu/tag/0151)
* [Stacks Project, Tag 05QY](https://stacks.math.columbia.edu/tag/05QY)
-/

@[expose] public section

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Functor

section DeltaFunctor

universe v₁ v₂ u₁ u₂

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [HasZeroMorphisms 𝒜]
  (𝒟 : Type u₂) [Category.{v₂} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]

/-- The structure of a `δ`-functor on a functor `G : 𝒜 ⥤ 𝒟`: a natural morphism `δ : G(C) ⟶ G(A)⟦1⟧`
for every short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0`, such that `G(A) ⟶ G(B) ⟶ G(C) ⟶ G(A)⟦1⟧` is a
distinguished triangle. -/
@[stacks 0150]
structure DeltaFunctorStructure (G : 𝒜 ⥤ 𝒟) where
  /-- The connecting morphism `δ = δ_{A → B → C} : G(C) ⟶ G(A)⟦1⟧` attached to a short exact
  sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`. -/
  δ {S : ShortComplex 𝒜} (hS : S.ShortExact) : G.obj S.X₃ ⟶ (G.obj S.X₁)⟦(1 : ℤ)⟧
  /-- For every short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`, the triangle
  `(G(A), G(B), G(C), G(a), G(b), δ)` is a distinguished triangle of `𝒟`. -/
  distinguished {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    Triangle.mk (G.map S.f) (G.map S.g) (δ hS) ∈ distTriang 𝒟
  /-- The connecting morphism is natural: for every morphism `φ` of short exact sequences of
  `𝒜`, the square formed by `δ`, `G(φ)` and `G(φ)⟦1⟧` commutes. -/
  δ_naturality {S₁ S₂ : ShortComplex 𝒜} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
      (φ : S₁ ⟶ S₂) : δ h₁ ≫ (G.map φ.τ₁)⟦(1 : ℤ)⟧' = G.map φ.τ₃ ≫ δ h₂

end DeltaFunctor

section DeltaFunctorComp

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] {G : 𝒜 ⥤ 𝒟}

/-- The composite of a `δ`-functor `G` with an exact functor `F` of pretriangulated categories is a
`δ`-functor. Its connecting morphisms are the composites `F(G(C)) ⟶ F(G(A)⟦1⟧) ≅ F(G(A))⟦1⟧`. -/
@[stacks 0151 "(1)", simps]
noncomputable def DeltaFunctorStructure.comp (d : G.DeltaFunctorStructure 𝒜 𝒟)
    {𝒟' : Type u₃} [Category.{v₃} 𝒟'] [HasZeroObject 𝒟'] [HasShift 𝒟' ℤ] [Preadditive 𝒟']
    [∀ n : ℤ, (shiftFunctor 𝒟' n).Additive] [Pretriangulated 𝒟']
    (F : 𝒟 ⥤ 𝒟') [F.CommShift ℤ] [F.IsTriangulated] :
    (G ⋙ F).DeltaFunctorStructure 𝒜 𝒟' where
  δ hS := F.map (d.δ hS) ≫ (F.commShiftIso (1 : ℤ)).hom.app (G.obj _)
  distinguished hS := F.map_distinguished _ (d.distinguished hS)
  δ_naturality h₁ h₂ φ := by
    have hξ := (F.commShiftIso (1 : ℤ)).hom.naturality (G.map φ.τ₁)
    simp only [Functor.comp_map] at hξ ⊢
    rw [Category.assoc, ← hξ, ← F.map_comp_assoc, d.δ_naturality h₁ h₂ φ, F.map_comp_assoc]

end DeltaFunctorComp

end CategoryTheory.Functor

add_to_stacks 05QY CategoryTheory.Functor.IsTriangulated.instAdditive

add_to_stacks 0145 "triangulated category: TR4 (the octahedron axiom) on top of \
  `Pretriangulated` (TR1-TR3); `Octahedron.m₁, m₃` are the maps `a, b` of TR4"
  CategoryTheory.IsTriangulated
