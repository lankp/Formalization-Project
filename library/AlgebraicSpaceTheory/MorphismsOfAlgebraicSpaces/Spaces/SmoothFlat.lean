/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Preliminaries.Tags.StacksAttribute

/-!
# Smooth morphisms of algebraic spaces are flat

A smooth morphism of algebraic spaces is flat.

## References

* [Stacks Project, Tag 04TA](https://stacks.math.columbia.edu/tag/04TA)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

/-- A smooth morphism of algebraic spaces is flat. -/
@[stacks 04TA]
theorem isFlat_of_isSmooth
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (hf : IsSmooth B S hS f) :
    IsFlat B S hS f := by
  intro U V a b h ha hb comm
  let := hf U V a b h ha hb comm
  infer_instance

end AlgebraicGeometry.Space

end
