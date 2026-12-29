/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.AlgebraicGeometry.Normalization
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme

/-!
# Normalization of an algebraic space

Let `F` be an algebraic space over `S` each of whose étale scheme charts has finitely many
irreducible components over every quasi-compact open. Then `F` has a normalization: an
algebraic space `F^ν` over `S` together with a morphism `F^ν ⟶ F` whose base change along
every surjective étale scheme chart `U ⟶ F` is the normalization `U^ν ⟶ U` of that chart.

This module introduces the normalization as *data*. The source proof constructs it from one
surjective étale presentation `F = U/R` by normalizing both `U` and `R`, and then proves the
construction independent of the presentation; the chart condition recorded here is the
conclusion of that independence, so it holds for every surjective étale chart at once and in
particular for the identity chart when `F` is representable.

## Main results

* `AlgebraicGeometry.Space.isSurjective_id` and `AlgebraicGeometry.Space.isEtale_id`: the
  identity of a presheaf on the big fppf site of `S` is surjective and étale. Together with
  `AlgebraicGeometry.Space.isSmooth_id` these are the three relative properties an identity
  presentation has to have; like that lemma they are untagged, since Stacks 041D is their
  home.

## Implementation notes

The chart condition is an existential statement about a scheme `Uν` *of the site*: the
normalized chart has to be small enough to be an object of the chosen big fppf site. This is
a genuine constraint and not a bookkeeping detail, since `BigFppfSite.Contains` is a bound on
`AlgebraicGeometry.Scheme.size`.

The finiteness hypothesis `hU` needed to form the normalization of a chart is existentially
bound inside the chart condition rather than imposed as a field. This makes the condition
self-contained — the hypothesis is part of what a normalization asserts about each of its
charts — and `finite_irreducibleComponents_of_chart` recovers it.

No declaration here carries the tag of the source lemma: the lemma asserts that such data
*exists*, and only the construction is entitled to the tag.

`AlgebraicGeometry.Space.isSurjective_id` and `AlgebraicGeometry.Space.isEtale_id` are stated
for an arbitrary presheaf, not just for a representable one: the proofs are the identity on
points and the unit law for composition of charts, neither of which uses representability. They
sit here, next to their first consumer `AlgebraicGeometry.Space.NormalizationData.chart_self`.

`HasLocallyFiniteIrreducibleComponents` is likewise untagged. It is condition (2) of Tag 0BB1,
whose content is the equivalence of that condition with three others; a definition of one of
the conditions is not that equivalence, so the tag belongs to the equivalences and not here.

## References

* [Stacks Project, Tag 07U4](https://stacks.math.columbia.edu/tag/07U4)
* [Stacks Project, Tag 0BB1](https://stacks.math.columbia.edu/tag/0BB1)
* [Stacks Project, Tag 035N](https://stacks.math.columbia.edu/tag/035N)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The identity of a presheaf on the big fppf site of `S` is surjective on points**, because
the map it induces on points is the identity. -/
theorem isSurjective_id (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsSurjective B S hS (𝟙 X) :=
  fun x ↦ ⟨x, congrFun (pointsMap_id B S hS X) x⟩

/-- **The identity of a presheaf on the big fppf site of `S` is étale**, immediately from
Stacks 03FR: the composite of an étale morphism from a representable presheaf with the identity
is that morphism. -/
theorem isEtale_id (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsEtale B S hS (𝟙 X) := fun _ _ hφ ↦ by simpa using hφ

end AlgebraicGeometry.Space

end
