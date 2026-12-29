/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFamilyDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierBaseChange
public import SchemeTheory.PicardSchemesOfCurves.DivisorsOnSmoothCurves
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorFpqcSheaf
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorOfPoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hilbert functor of a smooth relative curve parametrizes divisors

Let `X ⟶ S` be smooth of relative dimension one and let `T` be a scheme over `S`. A degree-`d`
Hilbert family in `X` over `T` is a closed subscheme of `X ×_S T` that is finite locally free of
degree `d` over `T`. Section 0B9C of the Stacks Project says that the degree-`d` Hilbert functor
`Hilb^d_{X/S}` then parametrizes relative effective Cartier divisors: its value at `T` is the set
of relative effective Cartier divisors `D ⊂ X ×_S T` over `T` which are finite locally free of
degree `d` over `T`, compatibly with base change. This file proves that identification as a
natural isomorphism of functors on schemes over `S`.

The content is one inclusion: a degree-`d` Hilbert family is a relative effective Cartier divisor.
Relative dimension one is stable under base change, so `X ×_S T ⟶ T` is again smooth of relative
dimension one, and a closed subscheme of a smooth relative curve that is finite locally free over
the base is a relative effective Cartier divisor (Tag 0B9D, implication (1) implies (2)). The
other inclusion holds by definition, and both maps preserve the ideal sheaf, so naturality is
definitional.

## Main definitions

* `DCAG.Hilbert.RelativeEffectiveCartierDivisorOfRank` — a relative effective Cartier divisor
  in `X ×_S T` over `T`, finite locally free of degree `d` over `T`.
* `DCAG.Hilbert.relativeEffectiveCartierDivisorFunctorOfRank` — the functor of such divisors,
  acting by base change; base change preserves them by Tag 056Q.

## Main results

* `DCAG.Hilbert.HilbertFamily.isRelativeEffectiveCartierDivisor` — a degree-`d` Hilbert family
  on a smooth relative curve is a relative effective Cartier divisor.

## Implementation notes

*The degree is part of the divisor functor.* A relative effective Cartier divisor carries no
degree of its own, and without properness of `X ⟶ S` it need not even be finite over the base
(Tag 0B9D: (2) implies (1) needs `X ⟶ S` proper; that implication is
`AlgebraicGeometry.isFiniteLocallyFree_iff_isRelativeEffectiveCartierDivisor_of_isProper`). So
the functor `Hilb^d_{X/S}` is identified with the functor of relative effective Cartier divisors
that are finite locally free of degree `d` over the base, which is how the section and the lemmas
following it (0B9E, 0B9F) use it.

## References

* [Stacks Project, Tag 0B9C](https://stacks.math.columbia.edu/tag/0B9C)
* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
* [Stacks Project, Tag 056Q](https://stacks.math.columbia.edu/tag/056Q)
* [Stacks Project, Tag 062T](https://stacks.math.columbia.edu/tag/062T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

/-- **Stacks Project, Section 0B9C, forward inclusion.** On a scheme smooth of relative dimension
one over `S`, a degree-`d` Hilbert family in `X` over `T` is a relative effective Cartier divisor
on `X ×_S T` over `T`.

Smoothness of relative dimension one is stable under base change, so `X ×_S T ⟶ T` is again
smooth of relative dimension one; the family is finite locally free of degree `d` over `T`,
hence finite locally free, and a finite locally free closed subscheme of a smooth relative curve
is a relative effective Cartier divisor. -/
@[stacks 0B9C "the forward inclusion of the section's identification: a degree-`d` Hilbert \
family on a smooth relative curve is a relative effective Cartier divisor.  The identification \
itself, as a natural isomorphism of functors, is \
`DCAG.Hilbert.hilbertFunctorOfRankIsoRelativeEffectiveCartierDivisorFunctorOfRank`"]
theorem HilbertFamily.isRelativeEffectiveCartierDivisor {S : Scheme.{u}} {X T : Over S}
    [SmoothOfRelativeDimension 1 X.hom] {d : ℕ} (Z : HilbertFamily X T d) :
    DCAG.Divisors.IsRelativeEffectiveCartierDivisor
      ((Over.pullback T.hom).obj X).hom Z.ideal :=
  have : SmoothOfRelativeDimension 1 ((Over.pullback T.hom).obj X).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback X.hom T.hom) inferInstance
  have := Z.isFiniteLocallyFreeOfRank
  have := DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (Z.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom) d
  isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree _ _

end DCAG.Hilbert

end
