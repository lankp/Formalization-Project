/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothLocalProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import Mathlib.Data.List.TFAE

/-!
# Consequences of smooth locality on the source and target (Stacks 06F9, 06FA)

A property of morphisms of algebraic spaces over `S` which is smooth local on the
source-and-target (**Stacks 06F8**) is in particular smooth local on the source and smooth local
on the target in Mathlib's sense, is preserved by postcomposition with a smooth morphism, and
admits the seven equivalent local and covering criteria of **Stacks 06FA**. These are the facts
Stacks 06FM uses to transport such a property to morphisms of algebraic stacks.

All three parts of 06F9 reduce to the third field of 06F8: a property smooth local on the
source-and-target can be tested in a smooth neighbourhood of each point of the source, so each
locality statement is proved by producing, for a given point, a neighbourhood built from the
given covering family. The seven criteria of 06FA are compared the same way, each against the
pointwise condition, using `List.tfae_of_forall` with `P f` as the hub.

## Implementation notes

The property is a predicate on morphisms of presheaves, while Mathlib's
`CategoryTheory.MorphismProperty.IsLocalAtSource` and `IsLocalAtTarget` are stated for a
property of a category; the two locality results therefore use the inverse image of the property
along the inclusion of `AlgebraicGeometry.AlgebraicSpaces`, and the precoverage is
`AlgebraicGeometry.Space.Topology.smooth.precoverage` of Stacks 03YH.

Two facts that Stacks 041D supplies are proved here instead, because 041D is not in the library:
the identity of an algebraic space is smooth, and an
isomorphism of algebraic spaces is smooth. The first is Stacks 03MJ
(`AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart`) applied to a surjective
étale atlas with the identity as the chart morphism; the second follows from the first and
`CategoryTheory.MorphismProperty.RespectsIso` of the packaged smooth property, which comes from
its base-change stability (Stacks 03ZE). They are public but deliberately untagged: Stacks 041D
is their proper home, and `AlgebraicGeometry.Stack.isAlgebraicStack_schemeFibredCategory` needs
the first of them from outside this file.

No private helpers are needed for the pointwise `pointsMap_comp` and
`pointsMap_id`: they follow from the `@[simp]` lemmas of the same names in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/Points.lean`, stated there as
equalities of functions, so
the pointwise form is `congrFun` away.

These are tags of Chapter 74, Descent on Spaces.

## References

* [Stacks Project, Tag 06F9](https://stacks.math.columbia.edu/tag/06F9)
* [Stacks Project, Tag 06FA](https://stacks.math.columbia.edu/tag/06FA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Smoothness of identities and isomorphisms -/

/-- The identity of an algebraic space is smooth: by Stacks 03MJ it suffices to exhibit one
surjective étale chart square, and a surjective étale atlas with the identity as its chart
morphism is one. -/
theorem isSmooth_id {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) : IsSmooth B S hS (𝟙 X) := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@AlgebraicGeometry.Smooth.{u} : MorphismProperty Scheme.{u})
    Smooth.isEtaleLocalOnSourceAndTarget hX hX (𝟙 X)).mpr ?_
  refine ⟨U, U, a, a, 𝟙 U, haEtale, haEtale, haSurj, by simp, ?_⟩
  simp only [CategoryTheory.Functor.map_id]
  infer_instance

end AlgebraicGeometry.Space

end
