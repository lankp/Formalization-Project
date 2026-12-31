/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreGlue/Product.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegreClosedImmersion
public import SchemeTheory.ConstructionsOfSchemes.SegreGlue.Glue

/-!
# The Segre projection to the product

The pair of the two Segre projections is a morphism from `Proj` of the Segre product to the product
of the two projective spaces. If it is an isomorphism, the Segre embedding exists over every scheme.

## Main definitions

* `DCAG.AlgebraicGeometry.SegreGlue.segreProd`: The Segre projection from `Proj` of the Segre
  product to the product of the two integral models of projective space.

## Main results

* `DCAG.AlgebraicGeometry.SegreGlue.absoluteSegre_of_isIso_segreProd`: If the Segre projection to
  the product is an isomorphism then `DCAG.AlgebraicGeometry.SegreEmbedding.AbsoluteSegre n m`
  holds.
* `DCAG.AlgebraicGeometry.SegreGlue.exists_segreEmbedding_of_isIso_segreProd`: If the Segre
  projection to the product is an isomorphism, then for every scheme `S` there is a closed immersion
  of `ℙⁿ_S ×_S ℙᵐ_S` into `ℙ^{nm+n+m}_S` over `S`.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DCAG.AlgebraicGeometry.SegreGlue

universe u

/-- The Segre projection from `Proj` of the Segre product to the product of the two integral models
of projective space. -/
def segreProd (n m : ℕ) :
    SegreClosedImmersion.projSegre (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) ⟶
      projectiveSpaceOver m (projectiveSpaceAtUniverse.{u} n) :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  letI := DCAG.RingTheory.SegreProduct.gradingGradedAlgebra (ULift.{u} ℤ)
    (Fin (n + 1)) (Fin (m + 1))
  pullback.lift
    (projLeftGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
    (projRightGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
    (terminal.hom_ext _ _)

/-- If the Segre projection to the product is an isomorphism then
`DCAG.AlgebraicGeometry.SegreEmbedding.AbsoluteSegre n m` holds. -/
theorem absoluteSegre_of_isIso_segreProd (n m : ℕ) (h : IsIso (segreProd.{u} n m)) :
    SegreEmbedding.AbsoluteSegre.{u} n m :=
  SegreClosedImmersion.absoluteSegre_of_projSegreIso n m (asIso (segreProd.{u} n m))

/-- If the Segre projection to the product is an isomorphism, then for every scheme `S` there is a
closed immersion of `ℙⁿ_S ×_S ℙᵐ_S` into `ℙ^{nm+n+m}_S` over `S`. -/
theorem exists_segreEmbedding_of_isIso_segreProd (n m : ℕ) (S : Scheme.{u})
    (h : IsIso (segreProd.{u} n m)) :
    ∃ f : pullback ((projectiveSpaceOver n S) ↘ S) ((projectiveSpaceOver m S) ↘ S) ⟶
        projectiveSpaceOver (n * m + n + m) S,
      IsClosedImmersion f ∧
        f ≫ ((projectiveSpaceOver (n * m + n + m) S) ↘ S) =
          pullback.fst ((projectiveSpaceOver n S) ↘ S) ((projectiveSpaceOver m S) ↘ S) ≫
            ((projectiveSpaceOver n S) ↘ S) :=
  SegreEmbedding.exists_segreEmbedding_of_absolute n m S
    (absoluteSegre_of_isIso_segreProd n m h)

end DCAG.AlgebraicGeometry.SegreGlue
