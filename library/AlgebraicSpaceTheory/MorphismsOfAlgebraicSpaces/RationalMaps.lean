/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RationalMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import Preliminaries.Tags.StacksAttribute

/-!
# Dominant morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is *dominant* when its map on points has
dense image.

## Main definitions

* `AlgebraicGeometry.Space.IsDominant` is **Stacks 0ABL**: dominance of a morphism.

## Implementation notes

The point set is `AlgebraicGeometry.Space.points` of Stacks 03BU, the induced map is
`AlgebraicGeometry.Space.pointsMap`, and the topology is
`AlgebraicGeometry.Space.pointTopology` of Stacks 03BX, installed here as a local instance;
so dominance is literally `DenseRange` for the map on points and the usual topological API
applies to it without a conversion lemma. No algebraicity hypothesis enters the definition of a
dominant morphism, because the point topology needs none.

## References

* [Stacks Project, Tag 0ABL](https://stacks.math.columbia.edu/tag/0ABL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Dominant morphisms -/

section Dominant

variable {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces over `S` is *dominant* when the image of its map on points is
dense in the point space of the target. -/
@[stacks 0ABL, ega "I 2.2.6" "dominant"]
abbrev IsDominant (f : F ⟶ G) : Prop := DenseRange (pointsMap B S hS F f)

end Dominant

end AlgebraicGeometry.Space

end
