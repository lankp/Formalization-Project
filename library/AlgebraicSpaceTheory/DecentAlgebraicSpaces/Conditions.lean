/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/Conditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# Finiteness and separation conditions on algebraic spaces

Stacks, Tag 03JX lists nine conditions on an algebraic space `X`:

* `(α)`: `AlgebraicGeometry.Space.HasFiniteChartFibersAtEveryPoint`
* `(β)`: `AlgebraicGeometry.Space.HasFiniteRelationFiberAt` at every point
* `(γ)`: `AlgebraicGeometry.Space.HasFiniteChartAndRelationFibersAtEveryPoint`
* `(δ)`: `AlgebraicGeometry.Space.IsReasonableSpace`
* `(ε)`: `AlgebraicGeometry.Space.IsVeryReasonableSpace`
* `(ζ)`: `AlgebraicGeometry.Space.IsAbsolutelyZariskiLocallyQuasiSeparated`
* `(η)`: `AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated`
* `(θ)`: `CategoryTheory.Functor.IsRepresentable`
* `(ι)`: `AlgebraicGeometry.Space.IsQuasiSeparatedScheme`

## Main definitions

* `AlgebraicGeometry.Space.HasFiniteChartFibersAtEveryPoint`: every étale chart by an affine scheme
  has finite fibres
* `AlgebraicGeometry.Space.HasFiniteChartAndRelationFibersAt`: every étale chart `U` by an affine
  scheme and `U ×_X U` have finite fibres over a given point
* `AlgebraicGeometry.Space.HasFiniteChartAndRelationFibersAtEveryPoint`: this holds at every point
* `AlgebraicGeometry.Space.IsQuasiSeparatedScheme`: the space is represented by a quasi-separated
  scheme

## Implementation notes

The conditions `(α)` and `(γ)` are condition (2) of [Stacks, Tag 03JS] and condition (1) of
[Stacks, Tag 03JV] at every point.

## References

* [Stacks Project, Tag 03JS](https://stacks.math.columbia.edu/tag/03JS)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Finite fibres of charts -/

/-- Every étale chart of `X` by an affine scheme has finite fibres over the points of `X`: condition
`(α)` of [Stacks, Tag 03JX], with condition (2) of [Stacks, Tag 03JS]. -/
abbrev HasFiniteChartFibersAtEveryPoint : Prop :=
  ∀ (x : points B S hS X) (U : BigFppfOver B S hS),
    IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
    ∀ φ : yoneda.obj U ⟶ X,
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) φ →
      (pointsMap B S hS (yoneda.obj U) φ ⁻¹' {x}).Finite

/-! ### Finite fibres of charts and their relations -/

/-- For every étale chart `U ⟶ X` by an affine scheme, `U` and `U ×_X U` have finite fibres over the
point `x` ([Stacks, Tag 03JV (1)]). -/
@[stacks 03JV "part (1)"]
def HasFiniteChartAndRelationFibersAt (x : points B S hS X) : Prop :=
  ∀ U : BigFppfOver B S hS,
    IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
    ∀ φ : yoneda.obj U ⟶ X,
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) φ →
      (pointsMap B S hS (yoneda.obj U) φ ⁻¹' {x}).Finite ∧
        (pointsMap B S hS (pullback φ φ) (pullback.fst φ φ ≫ φ) ⁻¹' {x}).Finite

/-- For every étale chart `U ⟶ X` by an affine scheme, `U` and `U ×_X U` have finite fibres over the
points of `X`: condition `(γ)` of [Stacks, Tag 03JX], with condition (1) of [Stacks, Tag 03JV]. -/
abbrev HasFiniteChartAndRelationFibersAtEveryPoint : Prop :=
  ∀ x : points B S hS X, HasFiniteChartAndRelationFibersAt B S hS X x

/-! ### Quasi-separated schemes -/

/-- The presheaf `X` is represented by a quasi-separated scheme over `S`: condition `(ι)` of
[Stacks, Tag 03JX]. -/
abbrev IsQuasiSeparatedScheme : Prop :=
  ∃ U : BigFppfOver B S hS,
    QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) ∧
      Nonempty (X.RepresentableBy U)

end AlgebraicGeometry.Space

end
