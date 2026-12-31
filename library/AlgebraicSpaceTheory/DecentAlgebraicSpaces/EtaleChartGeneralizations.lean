/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDimensionFunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Generalizations along étale charts of decent algebraic spaces

## Main results

* `AlgebraicGeometry.Space.exists_specialization_lift_of_isDecentSpace`: generalizations lift along
  the étale charts of a decent algebraic space
* `AlgebraicGeometry.Space.generalizingMap_pointsMap_of_isDecentSpace`: the same as a
  `GeneralizingMap`

## References

* [Stacks Project, Tag 03IL](https://stacks.math.columbia.edu/tag/03IL)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsDecentSpace B S hS X)

include hX

/-- Let `x' ⤳ x` be points of a decent algebraic space `X`. For every étale chart `U ⟶ X`, every
point of `U` over `x` is a specialization of a point over `x'` ([Stacks, Tag 03IL]). -/
@[stacks 03IL]
theorem exists_specialization_lift_of_isDecentSpace (x x' : points B S hS X) (hs : x' ⤳ x)
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)
    (p : points B S hS (yoneda.obj U)) (hp : pointsMap B S hS (yoneda.obj U) φ p = x) :
    ∃ p' : points B S hS (yoneda.obj U),
      p' ⤳ p ∧ pointsMap B S hS (yoneda.obj U) φ p' = x' := by
  obtain ⟨q, rfl, -, hq⟩ := hX x'
  refine exists_specializes_pointsMap_eq_of_isEtale B S hS hs (fun V hV ψ hψ ↦ ?_) U φ hφ p hp
  have := hV
  exact finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism B S hS q hq inferInstance ψ hψ

/-- Generalizations lift along the map on points of an étale chart of a decent algebraic space. -/
theorem generalizingMap_pointsMap_of_isDecentSpace (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ) :
    GeneralizingMap (pointsMap B S hS (yoneda.obj U) φ) := fun p y hy ↦
  exists_specialization_lift_of_isDecentSpace B S hS X hX _ y hy U φ hφ p rfl

end AlgebraicGeometry.Space

end
