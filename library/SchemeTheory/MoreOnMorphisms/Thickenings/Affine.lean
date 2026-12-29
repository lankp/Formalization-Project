/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Thickenings/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.AffineFromFiniteSurjective
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# Affineness of a thickening

Any thickening of an affine scheme is affine. A thickening is a closed immersion, hence a finite
morphism, and it is surjective, so the target of a finite surjective morphism with affine source
is affine.

## Main results

* `DCAG.Thickenings.isAffine_of_isThickening`: the ambient scheme of a thickening of an affine
  scheme is affine.

## References

* [Stacks Project, Tag 01ZT](https://stacks.math.columbia.edu/tag/01ZT)
* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Thickenings

/-- **A thickening of an affine scheme is affine.** A closed immersion is a finite morphism, and
a thickening is surjective, so this is the affineness of the target of a finite surjective
morphism with affine source. -/
@[stacks 06AD]
theorem isAffine_of_isThickening {X X' : Scheme.{u}} {i : X ⟶ X'} (hi : IsThickening i)
    [IsAffine X] : IsAffine X' :=
  have := hi.1
  have : Surjective i := ⟨hi.2⟩
  AffineFromFiniteSurjective.isAffine_of_finite_surjective i

end DCAG.Thickenings

end
