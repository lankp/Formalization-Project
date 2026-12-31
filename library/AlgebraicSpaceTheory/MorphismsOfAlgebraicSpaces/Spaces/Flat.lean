/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# Flat and surjective morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsFlat`: flat morphisms.
* `AlgebraicGeometry.Space.IsSurjective`: surjective morphisms.

## References

* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 03ML, part (1).** A morphism of algebraic spaces over `S` is flat if the morphism of
schemes of every commutative square of étale charts is flat. -/
@[stacks 03ML "part (1)", stacks 03MK "flat morphisms of algebraic spaces"]
abbrev IsFlat (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@_root_.AlgebraicGeometry.Flat.{u} : MorphismProperty Scheme.{u}) f

/-- **Stacks 03ME.** A morphism of algebraic spaces over `S` is surjective if it is surjective on
points. -/
@[stacks 03ME]
abbrev IsSurjective (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  Function.Surjective (pointsMap B S hS X f)

end AlgebraicGeometry.Space

end
