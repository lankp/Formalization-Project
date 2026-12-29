/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineRepresentableDischarged.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineRepresentable
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorClosedImmersion

/-!
# The affine representability reduction with its closed-immersion input discharged

`SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineRepresentable` reduces
representability of the degree-`d` Hilbert functor of an affine scheme over an affine base to
two cited inputs, both carried there as named hypotheses of type
`DCAG.Hilbert.ClosedImmersionRepresentability` and
`DCAG.Hilbert.AffineSpaceRepresentability`. One of the two is in fact available in this
development. This file supplies it and restates the reduction with only the other one left.

## Main results

* `DCAG.Hilbert.closedImmersionRepresentability` — the proposition
  `DCAG.Hilbert.ClosedImmersionRepresentability` is inhabited, i.e. the content of Stacks
  Tag 0B97 holds here.
* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isAffine'` — the reduction step with
  that input supplied rather than assumed, leaving representability for an affine space over an
  affine base as the only antecedent.

## Implementation notes

The content of Stacks Tag 0B97 is proved in this development, by
`DCAG.Hilbert.exists_closedSubschemeRepresentingHilbertFunctor` of
`SchemeTheory.PicardSchemesOfCurves.HilbertFunctorClosedImmersion`, whose conclusion is the
structure `DCAG.Hilbert.ClosedSubschemeRepresentingHilbertFunctor`. The stand-in
`DCAG.Hilbert.ClosedImmersionRepresentability` differs from it only in taking the closed
immersion hypothesis as an explicit argument rather than as an instance, so inhabiting the
stand-in is a matter of reinstating the instance. The proposition is retained because the theorems
of the imported module take it as an argument, and they are handed this term.

The other input, `DCAG.Hilbert.AffineSpaceRepresentability`, is the case of affine space,
which the source proves by an explicit universal construction. It is proved as
`DCAG.Hilbert.affineSpaceRepresentability` in
`SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineRepresentableUnconditional`, which
supplies it to the theorem below and carries the Stacks 0B99 registration on
`DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine`.

## References

* [Stacks Project, Tag 0B99](https://stacks.math.columbia.edu/tag/0B99)
* [Stacks Project, Tag 0B97](https://stacks.math.columbia.edu/tag/0B97)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Hilbert

/-! ### The closed-immersion input -/

/-- **Stacks 0B97, in the form `ClosedImmersionRepresentability` asserts it.** The Hilbert
functor of a closed subscheme is represented by a closed subscheme of the representing scheme of
the ambient one. This is `exists_closedSubschemeRepresentingHilbertFunctor` with the closed
immersion hypothesis moved from an instance to an explicit argument. -/
theorem closedImmersionRepresentability : ClosedImmersionRepresentability.{u} :=
  fun i hi d H_Y hY =>
    haveI := hi
    exists_closedSubschemeRepresentingHilbertFunctor i d H_Y hY

/-! ### The reduction with that input supplied -/

/-- **The source's reduction step for Stacks Tag 0B99, with the Stacks 0B97 input discharged.**
Let `X ⟶ S` be a morphism of affine schemes and let `d` be a natural number. Then the degree-`d`
Hilbert functor of points of `X` over `S` is represented by a scheme over `S`, given
representability for an affine space over an affine base.

This is `exists_representsHilbertFunctorOfRank_of_isAffine` with its first hypothesis supplied
rather than assumed: the content of Stacks 0B97 holds in this development, in the form
`closedImmersionRepresentability`. Over an affine base, `X` is a closed subscheme of an affine
space, and its Hilbert functor is therefore represented by a closed subscheme of the Hilbert
scheme of that affine space. The affine-space case is supplied in
`SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineRepresentableUnconditional`. -/
theorem exists_representsHilbertFunctorOfRank_of_isAffine' {S : Scheme.{u}} [IsAffine S]
    (X : Over S) [IsAffine X.left] (d : ℕ)
    (hAffineSpace : AffineSpaceRepresentability.{u}) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) :=
  exists_representsHilbertFunctorOfRank_of_isAffine X d closedImmersionRepresentability
    hAffineSpace

end DCAG.Hilbert

end
