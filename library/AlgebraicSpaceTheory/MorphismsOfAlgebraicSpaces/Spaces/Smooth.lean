/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Smooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# Smooth morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsSmooth`: smooth morphisms.
* `AlgebraicGeometry.Space.IsSmoothAt`: morphisms that are smooth at a point.

## References

* [Stacks Project, Tag 03ZC](https://stacks.math.columbia.edu/tag/03ZC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03ZC, part (1).** A morphism of algebraic spaces over `S` is smooth if the morphism of
schemes of every commutative square of étale charts is smooth. -/
@[stacks 03ZC "part (1): smooth morphisms"]
abbrev IsSmooth (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.Smooth.{u} : MorphismProperty Scheme.{u}) f

/-- **Stacks 03ZC, part (2).** A morphism of algebraic spaces over `S` is smooth at a point `x` of
its source if it is smooth on an open subspace that contains `x`. -/
@[stacks 03ZC "part (2): smooth at a point"]
abbrev IsSmoothAt (f : X ⟶ Y) (x : points B S hS X) : Prop :=
  ∃ U : Subfunctor X, IsOpenSubspace B S hS U ∧
    ∃ x' : points B S hS U.toFunctor,
      pointsMap B S hS U.toFunctor U.ι x' = x ∧ IsSmooth B S hS (U.ι ≫ f)

end AlgebraicGeometry.Space

end
