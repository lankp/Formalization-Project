/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FormalAlgebraization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Algebraization

/-!
# Adic fibres of an algebraic space over an affine base

Let `A` be a ring and `I ⊆ A` an ideal. The positive-order infinitesimal thickenings
`Spec (A / I ^ (n + 1))` of `AlgebraicGeometry.adicThickening` are schemes over `Spec A`, so
once a big fppf site contains both `Spec A` and every thickening they become objects of the
big fppf category over `Spec A`, and the Yoneda presheaves they represent are algebraic
spaces over `Spec A`. The *adic fibres* of an algebraic space over `Spec A` are its base
changes along those objects. They form an inverse system, and a morphism of algebraic spaces
over `Spec A` induces a morphism of the two inverse systems.

This is the vocabulary in which the formal algebraization theorems for algebraic spaces are
stated: the system of adic fibres is the formal completion of the space along the closed
subspace cut out by `I`, and algebraization asks for an actual morphism, closed subspace or
scheme inducing a prescribed compatible system of adic fibres.

## Main definitions

* `AlgebraicGeometry.Space.baseObject` is `Spec A` viewed as the terminal object of the big
  fppf category over itself.
* `AlgebraicGeometry.Space.adicThickeningObject` is the `n`-th thickening viewed as an object
  of the big fppf category over `Spec A`, with structure morphism
  `AlgebraicGeometry.Space.adicThickeningMap` to `baseObject` and transition morphism
  `AlgebraicGeometry.Space.adicThickeningSuccMap` into the next thickening.
* `AlgebraicGeometry.Space.adicFibre` is the base change of a presheaf over `baseObject`
  along `adicThickeningMap`, with transition morphism
  `AlgebraicGeometry.Space.adicFibreSucc`.
* `AlgebraicGeometry.Space.adicFibreMap` is the base change of a morphism over `baseObject`.

## Implementation notes

Positive powers are indexed by natural numbers, with index `n` denoting the quotient by
`I ^ (n + 1)`, as in `library/SchemeTheory/CohomologyOfSchemes/Algebraization.lean`.

Membership of the thickenings in the chosen big fppf site is a hypothesis `hSn`, because
`AlgebraicGeometry.BigFppfSite.Contains` is a size condition that no geometric hypothesis
supplies. It is only needed to regard the thickenings as objects of the site, hence to form
their Yoneda presheaves; it is not a restriction on `A` or `I`.

The adic fibre is the presheaf pullback `CategoryTheory.Limits.pullback`, as elsewhere in
the algebraic-space layer: fibre products of algebraic spaces are computed as presheaf
pullbacks and are again algebraic spaces by
`AlgebraicGeometry.isAlgebraicSpace_pullback`. The definitions here therefore apply to an
arbitrary presheaf over `baseObject` and do not take an algebraicity hypothesis; a client
proving something about algebraic spaces supplies it separately.

`AlgebraicGeometry.Space.baseObject` is an abbreviation for `Over.mk (𝟙 (B.obj hS))`, so it
is interchangeable with that term by `rfl` and a client may write either.

## References

* [Stacks Project, Tag 0A42](https://stacks.math.columbia.edu/tag/0A42)
* [Stacks Project, Tag 08BG](https://stacks.math.columbia.edu/tag/08BG)
* [Stacks Project, Tag 0A4Z](https://stacks.math.columbia.edu/tag/0A4Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (A : Type u) [CommRing A] (I : Ideal A) (B : BigFppfSite.{u})
  (hS : B.Contains (Spec (.of A))) (hSn : ∀ n, B.Contains (adicThickening A I n))

/-! ### The thickenings as objects of the big fppf category over the base -/

/-- The affine base, viewed as the terminal object of the big fppf category over itself. -/
abbrev baseObject : BigFppfOver B (Spec (.of A)) hS := Over.mk (𝟙 (B.obj hS))

end AlgebraicGeometry.Space

end
