/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactMonomorphicFieldRepresentative

/-!
# Decent algebraic spaces and decent morphisms

## Main definitions

* `AlgebraicGeometry.Space.IsDecentSpace`: every point of an algebraic space is represented by a
  quasi-compact monomorphism from the spectrum of a field
* `AlgebraicGeometry.Space.IsDecent`: every base change of a morphism to a scheme is a decent space

## Implementation notes

Decency of a space is defined by condition (4) of [Stacks, Tag 03JV]. The suffix `Space` separates
the condition on a space from the one on a morphism.

## References

* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
* [Stacks Project, Tag 03KZ](https://stacks.math.columbia.edu/tag/03KZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The absolute conditions -/

section Absolute

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An algebraic space over `S` is *decent* if each of its points is represented by a quasi-compact
monomorphism from the spectrum of a field ([Stacks, Tag 03I8], with condition (4) of [Stacks, Tag
03JV]). -/
@[stacks 03I8 "decent"]
abbrev IsDecentSpace : Prop :=
  ∀ x : points B S hS F, HasQuasiCompactMonomorphicFieldRepresentative B S hS F x

/-- Every point of a decent algebraic space is represented by a monomorphism from the spectrum of a
field. -/
theorem IsDecentSpace.hasMonomorphicFieldRepresentative
    (h : IsDecentSpace B S hS F) (x : points B S hS F) :
    HasMonomorphicFieldRepresentative B S hS F x :=
  (h x).hasMonomorphicFieldRepresentative B S hS F

end Absolute

/-! ### The relative conditions -/

section Relative

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism `X ⟶ Y` of algebraic spaces over `S` is *decent* if `T ×_Y X` is decent for every
morphism `T ⟶ Y` from a scheme ([Stacks, Tag 03KZ]). -/
@[stacks 03KZ "decent morphism"]
abbrev IsDecent (f : X ⟶ Y) : Prop :=
  ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
    IsDecentSpace B S hS (pullback g f)

end Relative

end AlgebraicGeometry.Space

end
