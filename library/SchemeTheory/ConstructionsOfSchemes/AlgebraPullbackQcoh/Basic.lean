/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The base change of an affine morphism is affine

## Main results

* `DCAG.AffineAlgebraEquivalence.isAffineHom_pullback_hom`: the statement for the functor
  `Over.pullback g`.

## References

* [Stacks Project, Tag 01SD](https://stacks.math.columbia.edu/tag/01SD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The base change along `g : T ⟶ S` of a scheme affine over `S` is affine over `T`. -/
theorem isAffineHom_pullback_hom {X : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] :
    IsAffineHom ((Over.pullback g).obj (Over.mk f)).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

end DCAG.AffineAlgebraEquivalence
