/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/RepresentablePermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# Monomorphic field-valued representatives pass to the source of a representable morphism

Stacks 0ABT says that decency and reasonableness pass from the target of a representable
morphism of algebraic spaces to its source. This file proves the part of that statement which
concerns monomorphic field-valued representatives: if every point of `Y` satisfies condition
(4) of Stacks 03JU — it is the class of a field-valued point whose presenting morphism is a
monomorphism — then so does every point of `X`, for any representable `f : X ⟶ Y`.

The argument is the one Stacks gives for property `(β)` of Stacks 03JX. Let `x` be a point of
`X` and let `Spec k ⟶ Y` be a monomorphic representative of its image. Representability of
`f` makes the fibre product `X ×_Y Spec k` an object of the site, the projection to `X` is a
monomorphism because monomorphisms are stable under base change, and `x` lifts to a point of
that fibre product by Stacks 03H4. The residue field at that lifted point presents it by a
monomorphism of schemes, so the composite is a monomorphic representative of `x`.

## Main results

* `AlgebraicGeometry.Space.hasMonomorphicFieldRepresentative_yoneda`: every point of a
  presheaf represented by an object of the site satisfies condition (4) of Stacks 03JU.
* `AlgebraicGeometry.Space.hasFiniteRelationFibersAtEveryPoint_of_relativelyRepresentable`
  reads the same conclusion as property `(β)` of Stacks 03JX.
* `AlgebraicGeometry.Space.hasFiniteRelationFibersAtEveryPoint_of_relativelyRepresentable_of_target`
  is the case `(β)` of Stacks 03KF: the same statement with property `(β)` of the target as
  hypothesis in place of condition (4) of Stacks 03JU.

## Implementation notes

The conclusion is condition (4) of Stacks 03JU — equivalently, through Stacks 03JU,
property `(β)` of Stacks 03JX — and not decency. Decency is
`AlgebraicGeometry.Space.IsDecentSpace`, which spells Stacks 03I8 with condition (4) of
Stacks 03JV — a monomorphism from a field spectrum which is moreover *quasi-compact* in the
sense of Stacks 03HE — and the only consequence of it available here is
`AlgebraicGeometry.Space.IsDecentSpace.hasMonomorphicFieldRepresentative`, which forgets the
quasi-compactness. Recovering it for the composite built below needs quasi-compactness of the
morphism `Spec κ(z) ⟶ Z` of Stacks 03HE from quasi-compactness of the underlying morphism of
schemes, which is the comparison of Stacks 03HG; that comparison is
`AlgebraicGeometry.Space.quasiCompact_schemeMap_isQuasiCompact`, and with it decency itself is
`AlgebraicGeometry.Space.isDecentSpace_of_relativelyRepresentable` in
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/PropertyGammaPermanence.lean`, which carries
both
Stacks 0ABT for the decent case and Stacks 03KF for property `(γ)`. The statements below are
therefore the weaker, condition-(4)-of-03JU forms, kept because they need no quasi-compactness
and so apply where it is not known. What remains unavailable is the equivalence of conditions
(1) and (4) of Stacks 03JV, which would let decency be read off condition `(γ)` instead.

Neither presheaf is assumed to be an algebraic space: only representability of the morphism
is used, together with the identification of the points of a represented presheaf with the
points of the representing scheme.

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03JU](https://stacks.math.columbia.edu/tag/03JU)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03KF](https://stacks.math.columbia.edu/tag/03KF)
* [Stacks Project, Tag 0ABT](https://stacks.math.columbia.edu/tag/0ABT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03JU, condition (4), for a scheme.** Every point of the presheaf represented by
an object of the big fppf site over `S` is the class of a field-valued point whose presenting
morphism is a monomorphism: the residue field at the corresponding point of the representing
scheme does it. -/
theorem hasMonomorphicFieldRepresentative_yoneda (T : BigFppfOver B S hS)
    (z : points B S hS (yoneda.obj T)) :
    HasMonomorphicFieldRepresentative B S hS (yoneda.obj T) z :=
  ⟨schemePointRepresentative B S hS T (pointsToScheme B S hS T z),
    class_schemePointRepresentative_pointsToScheme B S hS T z,
    mono_fieldMorphism_schemePointRepresentative B S hS T _⟩

end AlgebraicGeometry.Space

end
