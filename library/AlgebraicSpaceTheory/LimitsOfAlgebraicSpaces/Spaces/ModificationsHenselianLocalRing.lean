/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModificationsHenselianLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.TorIndependenceFlatBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.Modifications
public import Mathlib.CategoryTheory.Pi.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs

/-!
# Modifications of a decent algebraic space at a closed point and its henselian local ring

Let `X` be a decent algebraic space over a scheme `S` and let `x ∈ |X|` be a closed point whose
open complement `U = X ∖ {x}` has quasi-compact inclusion. Let `(W, w) → (X, x)` be an
elementary étale neighborhood with `W` affine and `w` the only point above `x` (Stacks 0BBP),
and let `R` be a henselization of the local ring of `W` at `w`, so that `R = 𝒪^h_{X, x}` by
Stacks 0EMY. With `V = Spec(R) ∖ {𝔪^h_x}` the base change along the canonical morphism
`Spec(R) ⟶ X` is a functor

`C_{X, x} ⟶ C_{Spec(R), V}`

from the category of morphisms `f : Y ⟶ X` of finite presentation with `f⁻¹(U) ⟶ U` an
isomorphism to the category of morphisms `g : Y ⟶ Spec(R)` of finite presentation with
`g⁻¹(V) ⟶ V` an isomorphism. These two categories and this functor are the data displayed in
Stacks 0BH0, whose assertion is that the functor is an equivalence of categories.

This file defines finite-presentation modifications, their base change, and the two categories
and the functor of the displayed equation.

## Main definitions

* `AlgebraicGeometry.Space.IsFinitePresentationModification` and
  `AlgebraicGeometry.Space.FinitePresentationModification` are the property and the category of
  algebraic spaces over `W` of finite presentation over `W` and unchanged over `W₀`.
* `AlgebraicGeometry.Space.ClosedPointNeighborhood.henselianSpace`,
  `AlgebraicGeometry.Space.ClosedPointNeighborhood.henselianClosedPoint` and
  `AlgebraicGeometry.Space.ClosedPointNeighborhood.openAwayFromClosedPoint` are `Spec(R)`, its
  closed point `𝔪^h_x` and the punctured spectrum `V`.

## Main results

The assertion of Stacks 0BH0, that this functor is an equivalence of categories, is
`ClosedPointNeighborhood.isEquivalence_henselianBaseChangeFunctor_of_isHenselization` in
`StacksFrontier/AlgebraicGeometry/Spaces/ModificationsHenselianLocalRingEquivalence.lean`.

## Implementation notes

The henselian local ring of Stacks 0BGW is a colimit taken over the elementary étale
neighborhoods of `x`, whose index category has objects one universe up; it therefore lives in
`CommRingCat.{u + 1}` and its spectrum is not a scheme of the big fppf site of `S`. It is
carried here instead as an abstract henselization `R` in `Type u` of the local ring of a chosen
elementary étale neighborhood at its distinguished point, which is what it is by Stacks 0EMY,
together with the containment of `Spec(R)` in the site. The canonical morphism
`Spec(R) ⟶ Spec(𝒪_{W, w}) ⟶ W ⟶ X` is then built from Mathlib's
`AlgebraicGeometry.Scheme.fromSpecStalk`, so the site object representing `Spec(R)` is
constructed rather than assumed.

That the punctured spectrum lands in `U` is checked on points and factors into three steps: the
maximal ideal of a henselization is extended from the base, so only the closed
point of `Spec(R)` lies over the closed point of `Spec(𝒪_{W, w})`; the morphism from the
spectrum of a local ring is a pre-immersion, hence injective on points, so only that closed
point lies over `w`; and `w` is the only point of `W` above `x`. The comparison between the
points of a represented presheaf and the points of the representing scheme is
`AlgebraicGeometry.Space.pointsToScheme` and the homeomorphism of Stacks 03BX.

Decency of the space, affineness of the chosen neighborhood and quasi-compactness of the
inclusion of `U` are part of the data, as in the source; the construction of the functor uses
only closedness of `x`, uniqueness of `w` above `x`, and the henselization property of `R`.

## References

* [Stacks Project, Tag 0BH0](https://stacks.math.columbia.edu/tag/0BH0)
* [Stacks Project, Tag 0BGY](https://stacks.math.columbia.edu/tag/0BGY)
* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
* [Stacks Project, Tag 0BBP](https://stacks.math.columbia.edu/tag/0BBP)
* [Stacks Project, Tag 0BGW](https://stacks.math.columbia.edu/tag/0BGW)
* [Stacks Project, Tag 0EMY](https://stacks.math.columbia.edu/tag/0EMY)
* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasLimit_cospan_presheaf_modificationsHenselian
    {Z₁ Z₂ Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : Z₁ ⟶ Z) (f : Z₂ ⟶ Z) :
    HasLimit (cospan g f) :=
  @HasLimitsOfShape.has_limit _ _ _ _ functorCategoryHasLimitsOfShape _

/-! ### Modifications of finite presentation -/

/-- The base change of a morphism of finite presentation along a morphism of algebraic spaces
is of finite presentation. -/
theorem isFinitePresentation_pullback_snd {F G Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (k : F ⟶ G)
    (g : Z ⟶ G) (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hZ : IsAlgebraicSpace B S hS Z) (hk : IsFinitePresentation B S hS k) :
    IsFinitePresentation B S hS (pullback.snd k g) := by
  have _hsb := isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS
  refine ⟨?_, isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback k g) hk.2.1,
    isQuasiSeparated_pullback_snd B S hS k g hk.2.2⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := fun ⦃X Y : AlgebraicSpaces B S hS⦄ (φ : X ⟶ Y) =>
      IsLocallyOfFinitePresentation B S hS φ.hom)
    (isPullback_homMk B S hS hF hZ hG
      (isAlgebraicSpace_pullback B S hS k g hF hZ hG)
      (IsPullback.of_hasPullback k g)) hk.1

end AlgebraicGeometry.Space

end
