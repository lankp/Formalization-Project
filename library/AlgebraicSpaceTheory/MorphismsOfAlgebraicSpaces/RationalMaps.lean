/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RationalMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dominant morphisms of algebraic spaces

A morphism of algebraic spaces is dominant if its map on points has dense image.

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

/-- A morphism of algebraic spaces is dominant if its map on points has dense image. -/
@[stacks 0ABL, ega "I 2.2.6" "dominant"]
abbrev IsDominant (f : F ⟶ G) : Prop := DenseRange (pointsMap B S hS F f)

end Dominant

end AlgebraicGeometry.Space

end
