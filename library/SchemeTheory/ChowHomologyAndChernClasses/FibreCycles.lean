/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FibreCycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Schemes.Glueing.ProjectiveLine

/-!
# The relative projective line and the fibres of a closed subscheme over its two sections

Let `f : X ⟶ S` be a morphism of schemes. The *relative projective line* `ℙ¹_S` is the base
change to `S` of the projective line over the integers, and `X ×_S ℙ¹_S` is the family of
projective lines over `X`. Every integral point `e : Spec ℤ ⟶ ℙ¹_ℤ` induces a constant section
`X ⟶ X ×_S ℙ¹_S`; taking `e` to be the origin of the first or of the second affine chart gives
the *zero section* and the *infinity section*. For a closed subscheme `Z ⊆ X ×_S ℙ¹_S` the
scheme-theoretic preimages of `Z` along these two sections are the *zero fibre* `Z₀` and the
*infinity fibre* `Z_∞`, regarded as closed subschemes of `X`.

Stacks Tag 02S5 asserts that, under bounds on the `δ`-dimensions of `Z`, `Z₀` and `Z_∞` and a
condition on the embedded points of `Z`, the cycles `[Z₀]_k` and `[Z_∞]_k` are rationally
equivalent. This file contains the geometry those statements are about: the construction of
`ℙ¹_S`, of the two sections and of the two fibres, together with their basic properties.

## Main definitions

* `DCAG.Chow.relativeProjectiveLine`: the projective line `ℙ¹_S` over a scheme `S`, with its
  `Scheme.Over S` structure.

## Implementation notes

The relative projective line is the base change of
`AlgebraicGeometry.projectiveLine (ULift ℤ)`, the two-chart gluing of Tag 01JE, along the
terminal morphism; the structure morphism is the first projection of that pullback. Writing
`ℙ¹_S` this way means that a point of `ℙ¹_ℤ` gives a point of `ℙ¹_S` over every base, which is
how `constantSection` is built: the data of a map to the pullback `X ×_S ℙ¹_S` is a map to `X`,
here the identity, and a map to `ℙ¹_S`, here `f` paired with the chosen integral point.

A closed subscheme is represented by `AlgebraicGeometry.Scheme.IdealSheafData` and its
scheme-theoretic preimage by `AlgebraicGeometry.Scheme.IdealSheafData.comap`, so the two fibre
operations are literally `comap` along the two sections and inherit its lattice-theoretic API.

The two integral points are the images of the origin of `Spec ℤ[T]` under the two chart
immersions. Their ranges, and hence the ranges of the two distinguished sections, are closed;
that is proved in `library/SchemeTheory/Schemes/Chow/FibreCycles/ClosedSections.lean` and
`library/SchemeTheory/ChowHomologyAndChernClasses/FibreCycles/SectionRange.lean`, which are not
imported here
so that this file stays at
the level of the constructions.

## References

* [Stacks Project, Tag 02S5](https://stacks.math.columbia.edu/tag/02S5)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Chow

/-- The projective line `ℙ¹_S` over a scheme `S`, as the base change of the projective line
over the integers along the terminal morphism of `S`. -/
public abbrev relativeProjectiveLine (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ)))

/-- The structure morphism of `ℙ¹_S` is the first projection of the defining pullback. -/
public instance relativeProjectiveLineOver (S : Scheme.{u}) :
    (relativeProjectiveLine S).Over S where
  hom := pullback.fst _ _

end DCAG.Chow

end
