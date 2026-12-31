/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafPresentation.lean,
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafPresentationUnconditional.lean and
StacksFrontier/AlgebraicGeometry/Spaces/EtaleEquivalenceRelationQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafChartFromDiagonal

/-!
# The quotient of a scheme by an étale equivalence relation

Let `s, t : R ⟶ U` be an étale equivalence relation in the big fppf site of `S`.  The
quotient sheaf `U/R` is an algebraic space over `S`, and `h_U ⟶ U/R` is surjective and étale.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_quotient`
* `AlgebraicGeometry.Space.quotientMap_surjective`, `AlgebraicGeometry.Space.quotientMap_etale`

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {R U : BigFppfOver B S hS} (s t : R ⟶ U)

/-- If the images of `t, s : R ⟶ U` in the schemes over `S` are étale and form an equivalence
relation, then the pre-relation of `s` and `t` is an étale equivalence relation. -/
theorem isEtaleEquivalenceRelation_relation
    (h : IsEquivalenceRelation ((Over.post (X := B.obj hS) B.inclusion).map t)
      ((Over.post (X := B.obj hS) B.inclusion).map s))
    (hs : Etale ((BigFppfOver.toScheme B S hS).map s))
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t)) :
    IsEtaleEquivalenceRelation (relation B S hS s t) where
  isEquivalenceRelation := by
    simpa only [relation, PreRelation.target, PreRelation.source, prod.lift_fst, prod.lift_snd]
  etale_source := by
    rw [relation, PreRelation.source, prod.lift_snd]
    exact hs
  etale_target := by
    rw [relation, PreRelation.target, prod.lift_fst]
    exact ht

variable [IsEtaleEquivalenceRelation (relation B S hS s t)]

/-- The quotient sheaf of an étale equivalence relation in the big fppf site of `S` is an algebraic
space over `S`. -/
@[stacks 02WW "the quotient sheaf is an algebraic space"]
theorem isAlgebraicSpace_quotient :
    IsAlgebraicSpace B S hS
      (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) (relation B S hS s t)).obj :=
  isAlgebraicSpace_quotientSheaf_of_relativelyRepresentable_diag B S hS U _
    (relativelyRepresentable_diag_quotientSheaf B S hS U _
      (isEffectiveDescentAlongCoveringSieve_monomorphisms_inf_lft B S hS))

/-- The morphism `h_U ⟶ U/R` is surjective. -/
@[stacks 02WW "the quotient map is surjective"]
theorem quotientMap_surjective :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientMap B S hS s t) :=
  quotientMap_surjective_of_relativelyRepresentable B S hS s t
    (relativelyRepresentable_quotientMap_of_isAlgebraicSpace B S hS s t
      (isAlgebraicSpace_quotient B S hS s t))

/-- The morphism `h_U ⟶ U/R` is étale. -/
@[stacks 02WW "the quotient map is étale"]
theorem quotientMap_etale :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientMap B S hS s t) :=
  quotientMap_etale_of_relativelyRepresentable B S hS s t
    (relativelyRepresentable_quotientMap_of_isAlgebraicSpace B S hS s t
      (isAlgebraicSpace_quotient B S hS s t))

end AlgebraicGeometry.Space
