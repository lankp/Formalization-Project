/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Finite type and quasi-finite morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsLocallyOfFiniteType`, `AlgebraicGeometry.Space.IsFiniteType`,
  `AlgebraicGeometry.Space.IsFiniteTypeAt`: morphisms locally of finite type, of finite type, and of
  finite type at a point.
* `AlgebraicGeometry.Space.IsLocallyQuasiFinite`, `AlgebraicGeometry.Space.IsQuasiFinite`,
  `AlgebraicGeometry.Space.IsQuasiFiniteAt`: morphisms that are locally quasi-finite, quasi-finite,
  and quasi-finite at a point.

## Main results

* `AlgebraicGeometry.Space.isQuasiFiniteAt_of_isOpenSubspace`: a morphism that is locally
  quasi-finite on an open subspace is quasi-finite at each of its points.
* `AlgebraicGeometry.Space.IsQuasiFiniteAt.exists_mem_range_pointsMap`: the converse.

## Implementation notes

For schemes, Mathlib's `AlgebraicGeometry.LocallyQuasiFinite` is a condition on the fibres. "Locally
quasi-finite" here is this condition together with "locally of finite type".

## References

* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03XF, part (1).** A morphism of algebraic spaces over `S` is locally of finite type if
the morphism of schemes of every commutative square of étale charts is. -/
@[stacks 03XF "part (1)", ega "I 6.6.2"]
abbrev IsLocallyOfFiniteType (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) f

/-- **Stacks 03XF, part (3).** A morphism of algebraic spaces over `S` is of finite type if it is
locally of finite type and quasi-compact. -/
@[stacks 03XF "part (3)"]
abbrev IsFiniteType (f : X ⟶ Y) : Prop :=
  IsLocallyOfFiniteType B S hS f ∧ IsQuasiCompact B S hS f

/-- **Stacks 03XJ, part (1).** A morphism of algebraic spaces over `S` is locally quasi-finite if
the morphism of schemes of every commutative square of étale charts is locally of finite type and
locally quasi-finite. -/
@[stacks 03XJ "part (1)"]
abbrev IsLocallyQuasiFinite (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) f

/-- **Stacks 03XJ, part (3).** A morphism of algebraic spaces over `S` is quasi-finite if it is
locally quasi-finite and quasi-compact. -/
@[stacks 03XJ "part (3)"]
abbrev IsQuasiFinite (f : X ⟶ Y) : Prop :=
  IsLocallyQuasiFinite B S hS f ∧ IsQuasiCompact B S hS f

/-! ### Finite type and quasi-finiteness at a point -/

/-- **Stacks 03XF, part (2).** A morphism of algebraic spaces over `S` is of finite type at a point
`x` of its source if it is locally of finite type on an open subspace that contains `x`. -/
@[stacks 03XF "part (2)"]
abbrev IsFiniteTypeAt (f : X ⟶ Y) (x : points B S hS X) : Prop :=
  ∃ U : Subfunctor X, IsOpenSubspace B S hS U ∧
    ∃ x' : points B S hS U.toFunctor,
      pointsMap B S hS U.toFunctor U.ι x' = x ∧
        IsLocallyOfFiniteType B S hS (U.ι ≫ f)

/-- **Stacks 03XJ, part (2).** A morphism of algebraic spaces over `S` is quasi-finite at a point
`x` of its source if it is locally quasi-finite on an open subspace that contains `x`. -/
@[stacks 03XJ "part (2)"]
abbrev IsQuasiFiniteAt (f : X ⟶ Y) (x : points B S hS X) : Prop :=
  ∃ U : Subfunctor X, IsOpenSubspace B S hS U ∧
    ∃ x' : points B S hS U.toFunctor,
      pointsMap B S hS U.toFunctor U.ι x' = x ∧
        IsLocallyQuasiFinite B S hS (U.ι ≫ f)

/-- A morphism that is locally quasi-finite on an open subspace is quasi-finite at each of its
points. -/
theorem isQuasiFiniteAt_of_isOpenSubspace {f : X ⟶ Y} (U : Subfunctor X)
    (hU : IsOpenSubspace B S hS U) (hf : IsLocallyQuasiFinite B S hS (U.ι ≫ f))
    (x' : points B S hS U.toFunctor) :
    IsQuasiFiniteAt B S hS f (pointsMap B S hS U.toFunctor U.ι x') :=
  ⟨U, hU, x', rfl, hf⟩

/-- A morphism that is quasi-finite at `x` is locally quasi-finite on an open subspace whose points
contain `x`. -/
theorem IsQuasiFiniteAt.exists_mem_range_pointsMap {f : X ⟶ Y} {x : points B S hS X}
    (h : IsQuasiFiniteAt B S hS f x) :
    ∃ U : Subfunctor X, IsOpenSubspace B S hS U ∧
      IsLocallyQuasiFinite B S hS (U.ι ≫ f) ∧
        x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  obtain ⟨U, hU, x', hx', hf⟩ := h
  exact ⟨U, hU, hf, x', hx'⟩

end AlgebraicGeometry.Space

end
