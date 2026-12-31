/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtalePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations

/-!
# Presentations of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.Presentation`: a presentation of an algebraic space `F` by a scheme `U`
  and an étale equivalence relation `R` on `U`.

## References

* [Stacks Project, Tag 0263](https://stacks.math.columbia.edu/tag/0263)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- **Definition of [Stacks, Tag 0263].** A presentation of an algebraic space `F` over `S`: a
scheme `U` over `S`, an étale equivalence relation `R` on `U`, and a surjective étale morphism
`U ⟶ F` with `R = U ×_F U`. -/
@[stacks 0263]
structure Presentation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_hF : IsAlgebraicSpace B S hS F) where
  /-- The presenting scheme over `S`. -/
  U : BigFppfOver B S hS
  /-- The scheme of relations over `S`. -/
  R : BigFppfOver B S hS
  /-- The target projection of the relation. -/
  target : R ⟶ U
  /-- The source projection of the relation. -/
  source : R ⟶ U
  /-- The two projections make `R` an étale equivalence relation on `U` over `S`. -/
  isEtaleEquivalenceRelation : DCAG.Groupoids.IsEtaleEquivalenceRelation
    (prod.lift ((Over.post B.inclusion).map target) ((Over.post B.inclusion).map source))
  /-- The atlas morphism from `U` to the algebraic space. -/
  toSpace : yoneda.obj U ⟶ F
  /-- The atlas is surjective after every representable base change. -/
  surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) toSpace
  /-- The atlas is étale after every representable base change. -/
  etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) toSpace
  /-- The relation is the fibre product `U ×_F U`. -/
  isPullback : IsPullback (yoneda.map target) (yoneda.map source) toSpace toSpace

end AlgebraicGeometry.Space
