/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineRepresentableUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineRepresentableDischarged
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineSpaceChartsRepresentable
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorOpenCoverRepresentable

/-!
# The Hilbert functor of an affine scheme over an affine base is representable

Let `X ⟶ S` be a morphism of affine schemes and let `d` be a natural number. Then the degree-`d`
Hilbert functor of points of `X` over `S` is representable.

## Main results

* `DCAG.Hilbert.affineSpaceRepresentability`: the degree-`d` Hilbert functor of an affine space
  `𝔸(n; S)` over an affine scheme `S` is representable.
* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine`: the degree-`d`
  Hilbert functor of an affine scheme over an affine base is representable.

## Implementation notes

The affine-space case is the gluing criterion
`DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isOpenHilbertSubfunctor` applied to the
chart subfunctors `DCAG.Hilbert.chartSubfunctor`, which are open, representable and cover the
field-valued points. The general case follows from it by
`DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isAffine'`, which embeds `X` as a closed
subscheme of an affine space over `S`.

## References

* [Stacks Project, Tag 0B99](https://stacks.math.columbia.edu/tag/0B99)
* [Stacks Project, Tag 0B97](https://stacks.math.columbia.edu/tag/0B97)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Hilbert

/-- For an affine scheme `S`, any index type `n` and any `d`, the degree-`d` Hilbert functor of
`𝔸(n; S)` over `S` is representable. -/
theorem affineSpaceRepresentability : AffineSpaceRepresentability.{u} := fun S _ n d =>
  exists_representsHilbertFunctorOfRank_of_isOpenHilbertSubfunctor (affineSpaceOver S n) d
    (chartSubfunctor S n d) (isOpenHilbertSubfunctor_chartSubfunctor (S := S) (n := n) (d := d))
    (fun W => chartSubfunctor_representableBy W)
    (fun k _ g Z => exists_mem_chartSubfunctor_of_specField k g Z)

/-- Let `X ⟶ S` be a morphism of affine schemes and let `d` be a natural number. Then the
degree-`d` Hilbert functor of points of `X` over `S` is representable by a scheme over `S`. -/
@[stacks 0B99 "the degree-`d` Hilbert functor of an affine scheme over an affine base is \
representable by a scheme over `S`"]
theorem exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine {S : Scheme.{u}}
    [IsAffine S] (X : Over S) [IsAffine X.left] (d : ℕ) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) :=
  exists_representsHilbertFunctorOfRank_of_isAffine' X d affineSpaceRepresentability

end DCAG.Hilbert

end
