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
# The relative projective line

The *relative projective line* `ℙ¹_S` over a scheme `S` is the base change to `S` of the projective
line over the integers.

## Main definitions

* `DCAG.Chow.relativeProjectiveLine`: the projective line `ℙ¹_S` over a scheme `S`, with its
  `Scheme.Over S` structure.

## Implementation notes

The relative projective line is the base change of `AlgebraicGeometry.projectiveLine (ULift ℤ)`, the
gluing of two affine lines, along the terminal morphism; the structure morphism is the first
projection of that pullback. So a point of `ℙ¹_ℤ` gives a point of `ℙ¹_S` over every base.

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
