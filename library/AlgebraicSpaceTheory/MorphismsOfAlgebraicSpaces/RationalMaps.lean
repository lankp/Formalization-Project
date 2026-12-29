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
# Dominant morphisms and dominant rational maps of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is *dominant* when its map on points has
dense image. A rational map, that is a class of morphisms defined on dense open subspaces, is
*defined at a point* when one of its representatives has that point in its domain, and it is
*dominant* when every one of its representatives is a dominant morphism. Two algebraic spaces
with irreducible point spaces are *birational* when they are isomorphic by dominant rational
maps, and that happens exactly when they contain isomorphic nonempty open subspaces.

## Main definitions

* `AlgebraicGeometry.Space.IsDominant` is **Stacks 0ABL**: dominance of a morphism.
* `AlgebraicGeometry.Space.RationalMap.IsDominant` is **Stacks 0EMS**: dominance of a
  rational map.

## Implementation notes

The point set is `AlgebraicGeometry.Space.points` of Stacks 03BU, the induced map is
`AlgebraicGeometry.Space.pointsMap`, and the topology is
`AlgebraicGeometry.Space.pointTopology` of Stacks 03BX, installed here as a local instance;
so dominance is literally `DenseRange` for the map on points and the usual topological API
applies to it without a conversion lemma. No algebraicity hypothesis enters the definition of a
dominant morphism, because the point topology needs none. The rational-map notions are indexed
by the algebraicity hypothesis on the source, since `AlgebraicGeometry.Space.RationalMap` is.

Birationality is phrased as the existence of two dominant rational maps whose two composites
agree with the respective identities on dense open subspaces, which is what an isomorphism in
the category of irreducible algebraic spaces and dominant rational maps amounts to; no
category structure on the quotient of partial maps is needed for that, and the irreducibility
hypotheses, which single out the objects of that category, are carried as unused parameters.

## References

* [Stacks Project, Tag 0ABL](https://stacks.math.columbia.edu/tag/0ABL)
* [Stacks Project, Tag 0EMQ](https://stacks.math.columbia.edu/tag/0EMQ)
* [Stacks Project, Tag 0EMS](https://stacks.math.columbia.edu/tag/0EMS)
* [Stacks Project, Tag 0EMT](https://stacks.math.columbia.edu/tag/0EMT)
* [Stacks Project, Tag 0EMU](https://stacks.math.columbia.edu/tag/0EMU)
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
