/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactMonomorphicFieldRepresentative
public import Preliminaries.Tags.StacksAttribute

/-!
# Decent algebraic spaces, absolutely and relatively

An algebraic space over a scheme `S` is *decent* when every one of its points satisfies the
equivalent conditions of Stacks 03JV; equivalently, when it has property `(γ)` of
Stacks 03JX. It has property `(β)` of Stacks 03JX when every one of its points satisfies the
equivalent conditions of Stacks 03JU. A *morphism* of algebraic spaces has either property
when every base change of it along a scheme-valued point of its target has the corresponding
absolute property.

## Main definitions

* `AlgebraicGeometry.Space.HasFiniteRelationFibersAtEveryPoint` is property `(β)` of an
  algebraic space, and `AlgebraicGeometry.Space.IsDecentSpace` is decency of an algebraic
  space.
* `AlgebraicGeometry.Space.HasPropertyBeta` and `AlgebraicGeometry.Space.IsDecent` are the
  two relative conditions, for a morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.IsDecentSpace.hasMonomorphicFieldRepresentative` and
  `AlgebraicGeometry.Space.HasFiniteRelationFibersAtEveryPoint.hasFiniteRelationFiberAt`
  read off the pointwise content of the two absolute conditions, and
  `AlgebraicGeometry.Space.IsDecent.hasMonomorphicFieldRepresentative`,
  `AlgebraicGeometry.Space.HasPropertyBeta.hasFiniteRelationFiberAt` do the same for the
  two relative ones.

## Implementation notes

The two renames. Stacks 03I8 and 03KZ both call their condition "decent", one for a space
and one for a morphism, so the *object*-level predicate carries the suffix `Space`:
`IsDecentSpace` for 03I8 against `IsDecent` for 03KZ. This is exactly the convention F4 fixed
for `AlgebraicGeometry.Space.IsQuasiCompactSpace` (03E3, a space) against
`AlgebraicGeometry.Space.IsQuasiCompact` (03HE, a morphism). The "reasonable" and "very
reasonable" pairs of the same two tags carry the same rename; see
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/Reasonable.lean`.

What the two absolute conditions are spelled as. Stacks 03I8 defines decency by "the
equivalent conditions of Lemma 03JV hold at every point" and 03JX's property `(β)` by "the
equivalent conditions of Lemma 03JU hold at every point", so each formalization must pick
one of those conditions. `IsDecentSpace` uses condition (4) of 03JV
(`AlgebraicGeometry.Space.HasQuasiCompactMonomorphicFieldRepresentative`) and
`HasFiniteRelationFibersAtEveryPoint` uses condition (1) of 03JU
(`AlgebraicGeometry.Space.HasFiniteRelationFiberAt`). Stacks 03JU is proved — its four
conditions are compared in
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/RelationFibers.lean` and
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/MonomorphicFieldRepresentative.lean`, so
`HasFiniteRelationFibersAtEveryPoint` agrees with every other formulation of property `(β)`.
**Stacks 03JV is not proved in this repository**: only its condition (4) is stated, so
`IsDecentSpace` agrees with the other formulations of decency modulo equivalences that are
still open here, and a proof of 03JV should record the resulting `Iff` beside this name.

The relative conditions quantify over *all* morphisms from a representable presheaf into the
target, as the source does — not over a chosen cover of it — and `T ×_Y X` is the pullback in
the presheaf category. All four predicates are kept as `abbrev`s, as in the source statements, so
their quantifiers and the absolute predicates underneath are directly available to
base-change and composition statements.

The remaining parts of 03I8 and 03KZ — "reasonable" and "very reasonable", absolutely and
relatively — are in `library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/Reasonable.lean`, as
`AlgebraicGeometry.Space.IsReasonableSpace`,
`AlgebraicGeometry.Space.IsVeryReasonableSpace`, `AlgebraicGeometry.Space.IsReasonable` and
`AlgebraicGeometry.Space.IsVeryReasonable`. They are kept apart from this file because the
two notions have disjoint and substantial dependencies: decency rests on the points and
relation-fibres layer imported here, while reasonableness rests on Stacks 03JL
(`AlgebraicGeometry.Space.HasUniversallyBoundedFibers`) and through it on the finite
locally free layer, which no consumer of decency needs.

## References

* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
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

/-- **Stacks 03I8, decent.** An algebraic space over `S` is *decent* when every one of its
points satisfies the equivalent conditions of Stacks 03JV, taken here in the form of
condition (4): a quasi-compact monomorphism from the spectrum of a field. -/
@[stacks 03I8 "decent"]
abbrev IsDecentSpace : Prop :=
  ∀ x : points B S hS F, HasQuasiCompactMonomorphicFieldRepresentative B S hS F x

/-- A decent algebraic space has a monomorphic field-valued representative at every point,
which is condition (4) of Stacks 03JU. -/
theorem IsDecentSpace.hasMonomorphicFieldRepresentative
    (h : IsDecentSpace B S hS F) (x : points B S hS F) :
    HasMonomorphicFieldRepresentative B S hS F x :=
  (h x).hasMonomorphicFieldRepresentative B S hS F

end Absolute

/-! ### The relative conditions -/

section Relative

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03KZ, decent morphism.** A morphism of algebraic spaces over `S` is *decent*
when every base change of it along a morphism from a representable presheaf into its target
is a decent algebraic space. -/
@[stacks 03KZ "decent morphism"]
abbrev IsDecent (f : X ⟶ Y) : Prop :=
  ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
    IsDecentSpace B S hS (pullback g f)

end Relative

end AlgebraicGeometry.Space

end
