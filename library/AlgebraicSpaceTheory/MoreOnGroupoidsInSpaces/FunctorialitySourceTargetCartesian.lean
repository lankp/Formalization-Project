/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/FunctorialitySourceTargetCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange

/-!
# The inversion of a groupoid in functors is an involution

For a groupoid in functors `K` and an object `T`, the inverse of an arrow in `K.arrows.obj T` is
taken in the groupoid `K.Evaluation T` (`Deformation.inverseArrow`).  This file computes it for an
arrow whose endpoints are known only up to equations, and deduces that inversion is an involution.

## Main results

* `Deformation.inverseArrow_eq`: the inverse of an arrow through arbitrary identifications of its
  endpoints.
* `Deformation.inverseArrow_inverseArrow`: inversion is an involution.

That inversion commutes with a morphism of groupoids in functors is
`Deformation.GroupoidInFunctors.Hom.mapArrows_inverseArrow`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Deformation

universe u v w

variable {D : Type u} [Category.{v} D]

/-- The inverse of an arrow of an evaluated groupoid, read through *arbitrary* identifications
of the endpoints of the arrow rather than the definitional ones. This is the form in which
`Deformation.inverseArrow` can be applied to an arrow whose endpoints are known only up to two
equations, which is what both results below need. -/
theorem inverseArrow_eq (K : GroupoidInFunctors.{u, v, w} D) (T : D)
    {x y : K.Evaluation T} (a : K.arrows.obj T)
    (hx : K.source.app T a = x) (hy : K.target.app T a = y) :
    inverseArrow K T a =
      (K.evaluationArrowEquiv T y x
        (Groupoid.inv ((K.evaluationArrowEquiv T x y).symm ⟨a, hx, hy⟩))).1 := by
  cases hx
  cases hy
  unfold inverseArrow
  rfl

/-- The inverse of the point of the arrow functor underlying an arrow of an evaluated groupoid is
the point underlying the categorical inverse. This is `Deformation.inverseArrow_eq` with the
arrow, rather than the point, named; every statement below is first proved in this form and then
specialised, because an arbitrary point `a` occurs in the *type* of the arrow it names and so
cannot be substituted for. -/
theorem inverseArrow_val (K : GroupoidInFunctors.{u, v, w} D) (T : D)
    {x y : K.Evaluation T} (q : x ⟶ y) :
    inverseArrow K T (K.evaluationArrowEquiv T x y q).1 =
      (K.evaluationArrowEquiv T y x (Groupoid.inv q)).1 :=
  (inverseArrow_eq K T (K.evaluationArrowEquiv T x y q).1
        (K.evaluationArrowEquiv T x y q).2.1 (K.evaluationArrowEquiv T x y q).2.2).trans
    (congrArg (fun r : x ⟶ y => (K.evaluationArrowEquiv T y x (Groupoid.inv r)).1)
      ((Equiv.symm_apply_eq _).2 (Subtype.ext rfl)))

/-- Inversion of the arrows of an evaluated groupoid is an involution, for an arrow named by a
morphism of the evaluated groupoid. -/
theorem inverseArrow_inverseArrow_val (K : GroupoidInFunctors.{u, v, w} D) (T : D)
    {x y : K.Evaluation T} (q : x ⟶ y) :
    inverseArrow K T (inverseArrow K T (K.evaluationArrowEquiv T x y q).1) =
      (K.evaluationArrowEquiv T x y q).1 := by
  rw [inverseArrow_val, inverseArrow_val, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv,
    IsIso.inv_inv]

/-- A property of the arrows of an evaluated groupoid that holds for every arrow named by a
morphism of the evaluated groupoid holds for every arrow. -/
private theorem forall_arrow_of_forall_evaluationArrowEquiv
    (K : GroupoidInFunctors.{u, v, w} D) (T : D) (P : K.arrows.obj T → Prop)
    (h : ∀ {x y : K.Evaluation T} (q : x ⟶ y), P (K.evaluationArrowEquiv T x y q).1)
    (a : K.arrows.obj T) : P a := by
  simpa using
    h ((K.evaluationArrowEquiv T (K.source.app T a) (K.target.app T a)).symm ⟨a, rfl, rfl⟩)

/-- Inversion of the arrows of an evaluated groupoid is an involution. -/
theorem inverseArrow_inverseArrow (K : GroupoidInFunctors.{u, v, w} D) (T : D)
    (a : K.arrows.obj T) : inverseArrow K T (inverseArrow K T a) = a :=
  forall_arrow_of_forall_evaluationArrowEquiv K T
    (fun a => inverseArrow K T (inverseArrow K T a) = a) (inverseArrow_inverseArrow_val K T) a

end Deformation

end
