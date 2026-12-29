/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.SchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.ChartFactorization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.IntegralBirationalOverNormal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import SchemeTheory.PropertiesOfSchemes.Normal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Normalizations of a birational morphism of algebraic spaces

A decent algebraic space over a scheme `S` whose space of points has finitely many irreducible
components has a normalization. So a birational morphism `f : X ⟶ Y` of such spaces lifts to
the normalizations: the normalization morphism of `X` followed by `f` factors uniquely through
the normalization of `Y`, and the induced morphism `X^ν ⟶ Y^ν` is again birational. This is
**Stacks 0BBG**.

When `f` is in addition integral that induced morphism is an isomorphism, so the normalization
morphism of `Y` factors as `Y^ν ⟶ X ⟶ Y` with first leg the normalization of `X`. This is
**Stacks 0BBH**.

## Main results

* `AlgebraicGeometry.Space.localRingDimension_eq_zero_of_isBirational`: a birational morphism
  of decent algebraic spaces carries points of codimension `0` to points of codimension `0`.

The existence of the normalizations, and with it the whole of **Stacks 0BBG**, is in
`StacksFrontier.AlgebraicGeometry.Spaces.BirationalNormalizationExistence`:
`AlgebraicGeometry.Space.hasLocallyFiniteIrreducibleComponents_of_isDecentSpace` shows that a
decent algebraic space with finitely many irreducible components satisfies the equivalent
conditions of Stacks 0BB1, `AlgebraicGeometry.Space.nonempty_normalizationData_of_isDecentSpace`
is then the first clause of **Stacks 0BBG**, that its normalization exists, and
`AlgebraicGeometry.Space.exists_normalizationData_isBirational_lift_of_isBirational` is
**Stacks 0BBG**: the normalizations exist, the square commutes and the induced morphism is
birational, with no normalization assumed.

## Implementation notes

The normalization of an algebraic space is `AlgebraicGeometry.Space.NormalizationData`, a
morphism from an algebraic space whose base change along every surjective étale scheme chart of
the target is the normalization of that chart. Existence of such data is the existence half of
Stacks 07U4, `AlgebraicGeometry.Space.nonempty_normalizationData`, whose hypothesis is
condition (2) of Stacks 0BB1. A decent algebraic space with finitely many irreducible
components meets that condition — this is the route the source takes, through Stacks 0BB9 —
and `AlgebraicGeometry.Space.hasLocallyFiniteIrreducibleComponents_of_isDecentSpace`, in
`StacksFrontier.AlgebraicGeometry.Spaces.BirationalNormalizationExistence`, records it: Stacks 0BB9
gives the first clause of its condition (2), that every quasi-compact scheme étale over the space
has finitely many irreducible components, and that is condition (2) of Stacks 0BB1 by the
equivalence with its condition (4). So the first clause of Stacks 0BBG is available, and
`AlgebraicGeometry.Space.exists_normalizationData_isBirational_lift_of_isBirational`, in the
same module, states the lemma with the two normalizations existentially quantified rather than
assumed.

The square, its uniqueness and the birationality are nevertheless proved for an *arbitrary*
choice of the two normalizations, as are the four parts of Stacks 0BB4 in
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization`; that is strictly stronger than
the statement for the constructed ones, and it is what the rest of the development consumes.
Those universally quantified forms keep the `@[stacks 0BBG]` registrations they carry on the base,
each naming the part of the lemma it proves for given normalizations; the whole lemma, with the
existence the source asserts, is registered on
`AlgebraicGeometry.Space.exists_normalizationData_isBirational_lift_of_isBirational`.
Stacks 0BBH is in the same universally quantified form, and identifies its factor `Y^ν ⟶ X`
with the normalization of `X` by exhibiting an isomorphism `Y^ν ≅ X^ν` over `X`, which is what
being a normalization means once the data is quantified over: normalizations are unique up to
unique isomorphism over the space.

The factorization is part (4) of Stacks 0BB4,
`AlgebraicGeometry.Space.NormalizationData.existsUnique_lift_hom`, applied to the composite
`X^ν ⟶ X ⟶ Y`. It asks for two things about that composite. Normality of its source is part (1)
of Stacks 0BB4. Preservation of codimension-zero points splits along the composite: the
normalization morphism of `X` bijects codimension-zero points by part (3) of Stacks 0BB4, and
`f` preserves them because on a decent algebraic space a point has codimension `0` exactly when
it is a generic point of an irreducible component, which is Stacks 0ABV, and birationality
bijects those generic points.

The birationality of the induced morphism `X^ν ⟶ Y^ν` is proved at the generic points. The
bijection there is the bijection on codimension-zero points of part (3) of Stacks 0BB4 on
both normalizations, composed with the bijection supplied by `f`, together with the fact
that a point of a normalization over a point of codimension zero has codimension zero. On
local rings the normalization morphism of `X` is *surjective* at a generic point — it need
not be injective, since it kills nilpotents — while `f` is an isomorphism there; so the
composite `X^ν ⟶ X ⟶ Y` is surjective on local rings at a generic point, hence so is
`X^ν ⟶ Y^ν` followed by the normalization morphism of `Y`, hence so is `X^ν ⟶ Y^ν`. That
last map is injective because its source is the local ring of the normal algebraic space
`Y^ν` at a point of codimension zero, which is a field. These inputs are
`AlgebraicGeometry.Space.NormalizationData.surjective_stalkMap_of_genericChart` and
`AlgebraicGeometry.Space.isField_genericChart_localRing_of_isNormal`.

For Stacks 0BBH the induced morphism `X^ν ⟶ Y^ν` is integral by part (2) of Stacks 081Z,
since its composite with the normalization morphism of `Y` is integral and that morphism,
being integral, is separated; it is then an isomorphism by Stacks 0B4E.

Birationality is `AlgebraicGeometry.Space.IsBirational`, which is parameterised by decency of
the source and the target, as the source statement is; the same decency is what Stacks 0ABV
needs to identify the codimension-zero points with the generic points of the irreducible
components.

## References

* [Stacks Project, Tag 07U4](https://stacks.math.columbia.edu/tag/07U4)
* [Stacks Project, Tag 081Z](https://stacks.math.columbia.edu/tag/081Z)
* [Stacks Project, Tag 0ABV](https://stacks.math.columbia.edu/tag/0ABV)
* [Stacks Project, Tag 0ACV](https://stacks.math.columbia.edu/tag/0ACV)
* [Stacks Project, Tag 0B4E](https://stacks.math.columbia.edu/tag/0B4E)
* [Stacks Project, Tag 0BB1](https://stacks.math.columbia.edu/tag/0BB1)
* [Stacks Project, Tag 0BB4](https://stacks.math.columbia.edu/tag/0BB4)
* [Stacks Project, Tag 0BB9](https://stacks.math.columbia.edu/tag/0BB9)
* [Stacks Project, Tag 0BBG](https://stacks.math.columbia.edu/tag/0BBG)
* [Stacks Project, Tag 0BBH](https://stacks.math.columbia.edu/tag/0BBH)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **A birational morphism of decent algebraic spaces preserves codimension zero.** On a decent
algebraic space a point has codimension `0` exactly when it is a generic point of an irreducible
component of the point space, which is Stacks 0ABV, and a birational morphism bijects those
generic points. -/
theorem localRingDimension_eq_zero_of_isBirational (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (hXdec : IsDecentSpace B S hS X) (hYdec : IsDecentSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsBirational B S hS hX hY hXdec hYdec hfiniteX hfiniteY f)
    (x : points B S hS X) (hx : localRingDimension B S hS x = 0) :
    localRingDimension B S hS (pointsMap B S hS X f x) = 0 :=
  (mem_genericPoints_iff_localRingDimension_eq_zero B S hS hY hYdec _).1
    ((hf.bijOn B S hS hX hY hXdec hYdec hfiniteX hfiniteY).mapsTo
      ((mem_genericPoints_iff_localRingDimension_eq_zero B S hS hX hXdec x).2 hx))

/-! ### Refining a chart at a point to one compatible with a chart at its image -/

/-- Open immersions of schemes pulled back to the site are stable under base change, because
open immersions of schemes are. -/
private local instance inverseImage_isOpenImmersion_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange where
  of_isPullback h hf := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @_root_.AlgebraicGeometry.IsOpenImmersion.{u})
    (h.map (BigFppfOver.toScheme B S hS)) hf

end AlgebraicGeometry.Space

end
