/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorClosedSubschemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorFpqcSheaf

/-!
# The Hilbert functor of points in terms of closed subschemes

Stacks Section 0B94 defines, for a morphism of schemes `X ⟶ S`, an integer `d ≥ 0` and a scheme `T`
over `S`,

`Hilb^d_{X/S}(T) = {Z ⊂ X_T closed subscheme such that Z → T is finite locally free of degree d}`,

and lets a morphism `T' ⟶ T` act by sending `Z` to its base change `Z_{T'} ⊂ X_{T'}`. That functor
is `DCAG.Hilbert.hilbertFunctorOfRank`, whose values `DCAG.Hilbert.HilbertFamily` record a
closed subscheme by its quasi-coherent ideal sheaf. This file describes these values as closed
subschemes of `X_T`, that is subobjects of `X_T` presented by a closed immersion, and identifies
the two descriptions.

## Main definitions

* `DCAG.Hilbert.hilbertSubobjects X T d` — the set `Hilb^d_{X/S}(T)`: the subobjects `Z` of `X_T`
  presented by a closed immersion `Z → X_T` for which `Z → T` is finite locally free of degree `d`.
* `DCAG.Hilbert.hilbertFamilyEquivHilbertSubobjects` — the bijection between degree-`d` Hilbert
  families over `T` and `hilbertSubobjects X T d`.

## Main results

* `DCAG.Hilbert.mk_mem_hilbertSubobjects_iff` — membership of the subobject presented by a
  monomorphism `Z → X_T` in `Hilb^d_{X/S}(T)` is exactly the condition of the section on that
  monomorphism: it is a closed immersion and `Z → T` is finite locally free of degree `d`.
* `DCAG.Hilbert.pullback_mem_hilbertSubobjects` — base change along `T' ⟶ T` carries
  `Hilb^d_{X/S}(T)` into `Hilb^d_{X/S}(T')`.
* `DCAG.Hilbert.hilbertFamilyEquivHilbertSubobjects_baseChange` and
  `DCAG.Hilbert.hilbertFamilyEquivHilbertSubobjects_map` — under the bijection, the action of
  `hilbertFunctorOfRank` on a morphism `T' ⟶ T` is base change of the closed subscheme.
* `DCAG.Hilbert.RepresentsHilbertFunctorOfRank.representableBy` — a representing scheme in the
  sense of `DCAG.Hilbert.RepresentsHilbertFunctorOfRank` represents `hilbertFunctorOfRank`.

## References

* [Stacks Project, Tag 0B94](https://stacks.math.columbia.edu/tag/0B94)
* [Stacks Project, Tag 01HJ](https://stacks.math.columbia.edu/tag/01HJ)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-- A scheme representing the degree-`d` Hilbert functor in the sense of
`DCAG.Hilbert.RepresentsHilbertFunctorOfRank` represents `hilbertFunctorOfRank X d`. -/
def RepresentsHilbertFunctorOfRank.representableBy {X H : Over S} {d : ℕ}
    (h : RepresentsHilbertFunctorOfRank X H d) : (hilbertFunctorOfRank X d).RepresentableBy H where
  homEquiv := h.family
  homEquiv_comp g f := HilbertFamily.ext (h.naturality g f)

end DCAG.Hilbert

end
