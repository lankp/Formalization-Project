/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FibreCycles/SectionRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.Schemes.Chow.FibreCycles.ClosedSections

/-!
# The image of a constant section of a family of projective lines

For `f : X ⟶ S`, the family `X ×_S ℙ¹_S` is also the product of `X` with `ℙ¹_ℤ` over the
terminal scheme, so it carries a projection to `ℙ¹_ℤ`. The constant section attached to an
integral point `e` of `ℙ¹_ℤ` is then the base change of `e` along that projection: the square

```
X ------------> X ×_S ℙ¹_S
|                   |
v                   v
Spec ℤ ----e----> ℙ¹_ℤ
```

is cartesian. Consequently the image of the constant section is the preimage of the image of
`e`, and is closed as soon as the image of `e` is. Applied to the two distinguished points of
`ℙ¹_ℤ`, this says that the zero and the infinity section of `X ×_S ℙ¹_S ⟶ X` have closed
image, which is what makes "the subscheme is not contained in the image of the section" the
right nondegeneracy hypothesis in Stacks Tag 02S4.

## Implementation notes

The cartesian square is obtained by cancellation, not by a hand-built cone: pasting the two
defining pullback squares of `X ×_S ℙ¹_S` and of `ℙ¹_S` exhibits `X ×_S ℙ¹_S` as the product of
`X` and `ℙ¹_ℤ` over the terminal scheme, and `CategoryTheory.IsPullback.of_right` then peels
off the right-hand square. The outer square needed for the cancellation is cartesian for a
cheap reason: its top edge is `constantSection f e ≫ pullback.fst`, which is the identity, and
its bottom edge is a morphism between terminal schemes, hence also an isomorphism.

The image statement follows because `CategoryTheory.IsPullback.isoPullback` identifies `X` with
the canonical pullback, whose first projection has image the preimage of the image of `e` by
`AlgebraicGeometry.Scheme.Pullback.range_fst`.

## References

* [Stacks Project, Tag 02S4](https://stacks.math.columbia.edu/tag/02S4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

variable {X S : Scheme.{u}} (f : X ⟶ S)
  (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ))

/-- The structure morphism of `ℙ¹_S` is the first projection of the defining pullback. -/
theorem relativeProjectiveLine_over_hom (S : Scheme.{u}) :
    (relativeProjectiveLine S ↘ S) =
      pullback.fst (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))) := rfl

end DCAG.Chow

end
