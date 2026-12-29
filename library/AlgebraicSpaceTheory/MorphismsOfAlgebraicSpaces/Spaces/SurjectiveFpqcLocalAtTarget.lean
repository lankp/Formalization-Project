/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SurjectiveFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# Surjectivity of morphisms of algebraic spaces is fpqc local on the base (Stacks 041Q)

Surjectivity of a morphism of algebraic spaces over `S` is surjectivity of the induced map on
the point sets of Stacks 03BU. This file collects it as a `CategoryTheory.MorphismProperty` on
the category of algebraic spaces over `S`, proves it stable under composition (Stacks 03MG) and
local on the base for the fpqc topology (Stacks 041Q), and derives the fppf form that the
relative properties of Stacks 03YK ask for as an instance argument.

## Main results

* `AlgebraicGeometry.Space.isSurjective_comp`: **Stacks 03MG**.

## Implementation notes

The fpqc locality is Stacks' own hint for 041Q: use Tag 03H4. One direction is exactly
`AlgebraicGeometry.Space.exists_point_of_isPullback` — a point of the target of a base change
and a point above its image amalgamate to a point of the fibre product — and the other needs a
point of the target to be lifted along the covering, which is `exists_point_of_fpqcCovering`
below.

That lifting is where the fpqc condition is used, and it is the only substantial argument here.
A point of `Y` is a class of field-valued points; a representative `p` has affine site object
`Spec κ`, so the fpqc condition applies to it and yields a *finite* affine family refining the
covering over `Spec κ`. Since `Spec κ` has a unique point, one member of that family already
carries a point above it, and the canonical field-valued point at its residue field
(`AlgebraicGeometry.Space.schemePointRepresentative`) maps into some `Yi i`; its image in `Y`
and `p` have a common extension, so they define the same point of `Y`.

The fppf form is `CategoryTheory.MorphismProperty.IsLocalAtTarget.of_le` against
`AlgebraicGeometry.Space.fppfPrecoverage_le_fpqcPrecoverage` (Stacks 0DFQ), exactly as for
smoothness in Stacks 0429.

## References

* [Stacks Project, Tag 041Q](https://stacks.math.columbia.edu/tag/041Q)
* [Stacks Project, Tag 03MG](https://stacks.math.columbia.edu/tag/03MG)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 0DFQ](https://stacks.math.columbia.edu/tag/0DFQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A composite of morphisms surjective on points is surjective on points. -/
@[stacks 03MG]
theorem isSurjective_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSurjective B S hS f) (hg : IsSurjective B S hS g) :
    IsSurjective B S hS (f ≫ g) := by
  intro z
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, Quot.inductionOn x (fun _ => rfl)⟩

end AlgebraicGeometry.Space

end
