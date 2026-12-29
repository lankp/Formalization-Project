/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsOfPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import Preliminaries.Tags.StacksAttribute

/-!
# Sections of a cartesian square of algebraic spaces (Stacks 02X2)

The fibre product of two algebraic spaces over a third is the fibre product of the underlying
presheaves (Stacks 02X2), so on the sections over a single object of the big fppf site it is the
set-theoretic fibre product. This file records the half of that statement which is a statement
about an arbitrary cartesian square rather than about the chosen fibre product: in a cartesian
square of algebraic spaces the two projections are **jointly injective on sections**, and a
compatible pair of sections is in their joint image.

## Implementation notes

Both are the universal property of the square applied to the representable algebraic space of
the test object, which is an algebraic space by Stacks 025Z
(`AlgebraicGeometry.isAlgebraicSpace_yoneda`); the translation between sections over a test
object and morphisms out of its representable presheaf is `CategoryTheory.yonedaEquiv`. This is
the same device as in `AlgebraicGeometry.Space.exists_point_of_isPullback`, which makes the
corresponding statement about field-valued points rather than about sections.

The square is one in the category `AlgebraicGeometry.AlgebraicSpaces` of Stacks 02X2, not one of
presheaves: that is the form in which the cartesian squares of a base change of a groupoid in
algebraic spaces (Stacks 0DTA) are recorded.

## References

* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The representable presheaf of an object of the big fppf site, as an algebraic space
(Stacks 025Z). -/
noncomputable abbrev yonedaSpace (T : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩

end AlgebraicGeometry.Space

end
