/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeCechComplex/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Finite products of affine open subschemes, and affineness over a semi-separated base

This file supplies the two geometric inputs needed by the relative Čech complex of Stacks
Tag 01XL: the degree `p` term of that complex is indexed by `(p + 1)`-tuples of members of a
finite affine open cover, and the object attached to such a tuple is the product, in `Over X`,
of the corresponding `Over.mk (T.f i)`.  To know that the term is quasi-coherent one needs

* that the product is again affine, which is the hypothesis `IsAffineHom (pullback.diagonal
  (terminal.from X))` — affineness of the diagonal of `X`, equivalently affineness of
  intersections of affine opens of `X` (Mathlib's `AlgebraicGeometry.IsAffineOpen.iInf`); and
* that the structure morphism of that product, composed with `f : X ⟶ S`, is an *affine*
  morphism, which needs no hypothesis on `f` at all but only affineness of the diagonal of `S`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeCechComplex.isAffineHom_of_isAffine_source`: every morphism
  from an affine scheme to a scheme with affine diagonal is an affine morphism.

## Implementation notes

An object `A : Over X` whose structure morphism is a monomorphism is subterminal, so there is at
most one morphism into it from any object; `over_hom_unique` records this.  Taking the product's
vertex to be an *open subscheme* therefore discharges both the `fac` and the `uniq` field of
`Fan.IsLimit.mk` with no computation, which is why the fan is built at the intersection rather
than transported from an abstract product.

The lift of a fan into that vertex is factored out as `fanLift` with its type written out.  This
is not cosmetic: `Scheme.Opens` is a `def`, and inside the `Fan.IsLimit.mk` application the
instance `IsOpenImmersion (commonOpen V).ι` is *not* found, although the same instance is found
immediately when the expected type is stated.  Giving `fanLift` a signature supplies that
expected type.

`isAffineHom_of_isAffine_source` is the cancellation
`MorphismProperty.hasOfPostcompProperty_iff_le_diagonal` at `P = Q = @IsAffineHom`, applied to
the factorisation `g ≫ terminal.from S = terminal.from W`; `RespectsIso` and the stability of
`P.diagonal` under base change have to be named explicitly, because instance search does not
find them for the bare `@IsAffineHom`.

## References

* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
* [Stacks Project, Tag 0BDX](https://stacks.math.columbia.edu/tag/0BDX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.RelativeCechComplex

variable {X : Scheme.{u}}

/-! ### The product of finitely many open subschemes -/

variable {α : Type} [Finite α] (V : α → Over X) [∀ a, IsOpenImmersion (V a).hom]

/-! ### Affineness of a morphism out of an affine scheme -/

/-- **Every morphism from an affine scheme to a scheme with affine diagonal is affine.**  This
is the cancellation property of `@IsAffineHom` with respect to its own diagonal, applied to the
factorisation of `terminal.from W` through `g`. -/
public theorem isAffineHom_of_isAffine_source {W S : Scheme.{u}} [IsAffine W] (g : W ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from S))] : IsAffineHom g := by
  have hri : MorphismProperty.RespectsIso (@IsAffineHom) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hdg : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.diagonal @IsAffineHom) :=
    MorphismProperty.IsStableUnderBaseChange.diagonal
  have hpost : MorphismProperty.HasOfPostcompProperty (@IsAffineHom)
      (MorphismProperty.diagonal @IsAffineHom) :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr le_rfl
  refine MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := MorphismProperty.diagonal @IsAffineHom) g (terminal.from S) ‹_› ?_
  have h : g ≫ terminal.from S = terminal.from W := terminal.hom_ext _ _
  rw [h]
  infer_instance

end DCAG.AlgebraicGeometry.RelativeCechComplex
