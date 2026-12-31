/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Conditions on a fibre of a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `Spec k ⟶ Y` a field-valued point. Two of the
conditions that [Stacks, Tag 0ACK] compares are defined here.

## Main definitions

* `AlgebraicGeometry.Space.IsDiscreteFieldFibrePoints`: the points of `Spec k ×_Y X` form a discrete
  space
* `AlgebraicGeometry.Space.IsQuasiFiniteAboveFieldValuedPoint`: `f` is quasi-finite at every point
  of `X` above the image of `Spec k`

## Main results

* `AlgebraicGeometry.Space.isQuasiFiniteAt_of_isLocallyQuasiFinite`: a locally quasi-finite morphism
  is quasi-finite at every point

## References

* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The points of the fibre of `f : X ⟶ Y` over a field-valued point form a discrete space. -/
@[stacks 0ACK "condition (5)"]
def IsDiscreteFieldFibrePoints (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) : Prop :=
  DiscreteTopology (points B S hS (fieldFibre B S hS f p))

/-- The morphism `f : X ⟶ Y` is quasi-finite at every point of `X` above the image of a field-valued
point of `Y`. -/
@[stacks 0ACK "condition (8)"]
def IsQuasiFiniteAboveFieldValuedPoint (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) : Prop :=
  ∀ x ∈ setFibre B S hS f p, IsQuasiFiniteAt B S hS f x

/-- A locally quasi-finite morphism from an algebraic space is quasi-finite at every point. -/
theorem isQuasiFiniteAt_of_isLocallyQuasiFinite (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (hf : IsLocallyQuasiFinite B S hS f) (x : points B S hS X) :
    IsQuasiFiniteAt B S hS f x := by
  obtain ⟨x, rfl⟩ := pointsMap_surjective_of_isIso B S hS (⊤ : Subfunctor X).ι x
  refine isQuasiFiniteAt_of_isOpenSubspace B S hS ⊤ (isOpenSubspace_top hX)
    (fun U V a b h ha hb hsq ↦ ?_) x
  refine hf U V (a ≫ (⊤ : Subfunctor X).ι) b h (MorphismProperty.RespectsIso.postcomp _ _ a ha) hb
    ?_
  rw [Category.assoc, hsq]

end AlgebraicGeometry.Space

end
