/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/GluedRepresentsFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionRepresentable

/-!
# The relative `Proj` represents what a scheme with the same charts represents

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S` and `F` the functor of quadruples,
extended to all schemes over `S` as the limit over the quasi-compact opens. If a scheme over `S`
with the charts `Proj 𝒜(U)` represents `F`, then so does the relative `Proj` of `𝒜`.

## Main definitions

* `RelativeProjQcohSheaf.relativeProjRepresentableByFunctorOfRepresentableBy`: the representation of
  `F` by the relative `Proj`.

## References

* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01O0](https://stacks.math.columbia.edu/tag/01O0)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The representation of `F` by the relative `Proj` given by a representation of `F` by a scheme
over `S` with the same charts. -/
def relativeProjRepresentableByFunctorOfRepresentableBy (P : RelativeProjData A)
    (hrep : (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme) :
    (F.limFunctor (situationAlgebra A)).RepresentableBy (relativeProj A).scheme :=
  representableByEquiv A P (F.limFunctor (situationAlgebra A)) hrep

/-- The morphism to the relative `Proj` given by an element of `F(T)` is the one to the given scheme
followed by the canonical isomorphism. -/
@[simp]
theorem relativeProjRepresentableByFunctor_homEquiv_symm (P : RelativeProjData A)
    (hrep : (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme) {T : Scheme.{u}}
    (ξ : (F.limFunctor (situationAlgebra A)).obj (op T)) :
    (relativeProjRepresentableByFunctorOfRepresentableBy A P hrep).homEquiv.symm ξ =
      hrep.homEquiv.symm ξ ≫ (canonicalIso A P).inv :=
  rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
