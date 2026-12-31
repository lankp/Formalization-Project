/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SeparatedFiniteTypeProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Morphisms of schemes of finite type over a base

A morphism of `FTS S` is separated and of finite type.  So it is proper if it is universally
closed.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace FTS

variable {S : Scheme.{u}}

/-- An object of `FTS S` is Noetherian if `S` is. -/
instance isNoetherian [IsNoetherian S] (X : FTS S) : IsNoetherian X.left where

/-- A morphism of `FTS S` is separated. -/
instance isSeparated_left {X Y : FTS S} (f : X ⟶ Y) : IsSeparated f.left := by
  have : IsSeparated (f.left ≫ Y.hom) := by
    rw [MorphismProperty.Over.w f]
    infer_instance
  exact IsSeparated.of_comp f.left Y.hom

/-- A morphism of `FTS S` is locally of finite type. -/
instance locallyOfFiniteType_left {X Y : FTS S} (f : X ⟶ Y) : LocallyOfFiniteType f.left := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [MorphismProperty.Over.w f]
    infer_instance
  exact locallyOfFiniteType_of_comp f.left Y.hom

/-- A universally closed morphism of `FTS S` is proper. -/
instance isProper_left_of_universallyClosed {X Y : FTS S} (f : X ⟶ Y)
    [UniversallyClosed f.left] : IsProper f.left where

end FTS

end AlgebraicGeometry
