/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/EtaleAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.Tags.StacksAttribute

/-!
# Étaleness at a point of an algebraic space

A morphism of algebraic spaces over a scheme `S` is étale at a point of its source when its
restriction to some open neighbourhood of that point is étale.

## Main definitions

* `AlgebraicGeometry.Space.IsEtaleAt` is étaleness of a morphism of algebraic spaces at a
  point of its source.

## Implementation notes

An open neighbourhood of the point is an open subspace of the source, in the sense of
`AlgebraicGeometry.Space.IsOpenSubspace`, which contains it; containment means that the
point lies in the image of the induced map `AlgebraicGeometry.Space.pointsMap` of the
inclusion. The restriction of the morphism is the composite of that inclusion with it.

## References

* [Stacks Project, Tag 04RH](https://stacks.math.columbia.edu/tag/04RH)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces is étale at a point if it is étale on an open subspace
containing that point. -/
@[stacks 04RH]
abbrev IsEtaleAt (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (x : points B S hS X) : Prop :=
  ∃ (U : Subfunctor X), IsOpenSubspace B S hS U ∧
    ∃ x' : points B S hS U.toFunctor,
      pointsMap B S hS U.toFunctor U.ι x' = x ∧ IsEtale B S hS (U.ι ≫ f)

end AlgebraicGeometry.Space

end
