/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/GluedRepresentsFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionRepresentable

/-!
# The glued relative Proj represents the functor of quadruples

Let `S` be a scheme and `A` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN). The functor
`F : Sch^{opp} ⟶ Sets` of the display 01NX is constructed, as
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.limFunctor`: on a quasi-compact test scheme its
value is the union over `d ≥ 1` of the sets `F_d(T)` of strict equivalence classes of quadruples,
which is `...RelativeProjQcohSheaf.F.functor`, and on a general test scheme it is the inverse
limit of those over the quasi-compact opens, which is what the source defines `F(T)` to be there;
its value on a morphism of test schemes is the pullback of a quadruple, and both functor laws are
proved. This file transports a representation of *that* functor along the canonical isomorphism of
Tag 01NZ, so that the relative homogeneous spectrum `Proj_S(A)` of Lemma 01NQ represents it.

The functor represented is `F.limFunctor` and not the raw union `F.functor`: on a test scheme
that is not quasi-compact a morphism need not factor through any single `U_d`, which is why the
source takes the inverse limit there, so `F.functor` realizes the display only on the
quasi-compact test schemes.

The representation transported is a hypothesis `hrep`, that a scheme over `S` carrying the same
projective-spectrum charts represents `F`, which is Tag 01NY. By
`...RelativeProjQcohSheaf.representableByEquiv` the two representability statements are
equivalent.

## Main results

* `...RelativeProjQcohSheaf.relativeProjRepresentableByFunctor`: `Proj_S(A)` represents the
  functor `F` of the display 01NX, given a scheme over `S` with the same projective-spectrum
  charts which represents it.

## References

* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Definition 01O0](https://stacks.math.columbia.edu/tag/01O0)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The relative homogeneous spectrum `Proj_S(A)` of Lemma 01NQ represents the functor `F` of
the display 01NX, through the canonical isomorphism over `S` (Stacks 01NZ,
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.existsUnique_isoOver`) with a scheme carrying the
same projective-spectrum charts which represents `F`. -/
def relativeProjRepresentableByFunctorOfRepresentableBy (P : RelativeProjData A)
    (hrep : (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme) :
    (F.limFunctor (situationAlgebra A)).RepresentableBy (relativeProj A).scheme :=
  representableByEquiv A P (F.limFunctor (situationAlgebra A)) hrep

/-- The morphism to `Proj_S(A)` attached to a point of `F` is the one to the given representing
scheme followed by the canonical isomorphism. -/
@[simp]
theorem relativeProjRepresentableByFunctor_homEquiv_symm (P : RelativeProjData A)
    (hrep : (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme) {T : Scheme.{u}}
    (ξ : (F.limFunctor (situationAlgebra A)).obj (op T)) :
    (relativeProjRepresentableByFunctorOfRepresentableBy A P hrep).homEquiv.symm ξ =
      hrep.homEquiv.symm ξ ≫ (canonicalIso A P).inv :=
  rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
