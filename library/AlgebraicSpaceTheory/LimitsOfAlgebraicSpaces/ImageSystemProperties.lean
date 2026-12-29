/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ImageSystemProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.NoetherianSpace
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Constructible
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeOpenness
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeStratification
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageValuativePoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants

/-!
# Properties of the system of scheme-theoretic images of a good diagram

Let `B = lim_i B_i` be the limit of a directed inverse system of Noetherian algebraic spaces
over a scheme `S` with affine transition morphisms — an
`AlgebraicGeometry.Space.NoetherianLimitSystem`, Stacks 0CP6 — and let `G` be a diagram

```
X ⟶ W
↓    ↓
B ⟶ B_i
```

as in Stacks 0CP8, that is, an `AlgebraicGeometry.Space.GoodDiagram`. Its inverse system
`AlgebraicGeometry.Space.GoodDiagram.imageSystem` sends a stage `i' ≥ i` to the
scheme-theoretic image `X_{i'}` of `X ⟶ B_{i'} ×_{B_i} W`, and Stacks 0CP9 identifies `X` with
its limit.

This file records the finiteness and separation properties of that system: each `X_{i'}` is a
quasi-compact, locally Noetherian algebraic space over `S` and the transition morphisms
`X_{i'} ⟶ X_{i''}` are affine. These are the hypotheses under which an inverse system of
algebraic spaces with affine transition morphisms may be fed to the limit criteria for
morphisms out of a limit, so they are what makes the system of images usable.

Each `X_{i'}` is a closed subspace of the base change `B_{i'} ×_{B_i} W` of the model, and
`B_{i'} ×_{B_i} W ⟶ B_{i'}` is a base change of the finite-type morphism `W ⟶ B_i`. All four
properties are read off from that: quasi-compactness because `B_{i'}` is quasi-compact and both
morphisms are quasi-compact; local Noetherianity because `B_{i'}` is locally Noetherian and both
morphisms are locally of finite type, which is Stacks 04ZK; affineness of the transitions
because the transition `B_{i'} ⟶ B_{i''}` of the system is affine and the square expressing
`B_{i'} ×_{B_i} W` as its base change is cartesian.

## Main results

The names below live in the namespace `AlgebraicGeometry.Space`, and those concerning a good
diagram in `AlgebraicGeometry.Space.GoodDiagram`; the namespace is omitted where a name is too
long to spell with it.

* `isQuasiSeparated_of_isAffineHom`: an affine morphism of algebraic spaces over `S` is
  quasi-separated.

## Implementation notes

`AlgebraicGeometry.Space.isQuasiSeparated_of_isAffineHom` repeats a private lemma of
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/FinitePresentationDescent.lean`; it is
restated
here, as the two-line composite of Stacks 0CZ1 and Stacks 03KK, rather than exported, so that
no other file is touched.

Quasi-separatedness of `X_{i'}` is the one property that does not follow from the data of a
good diagram alone: the structure records that `W ⟶ B_i` is of finite type, and a finite-type
morphism onto a Noetherian algebraic space has locally Noetherian quasi-compact source but need
not have quasi-separated source — `𝐀¹_k/𝐙` is locally Noetherian, quasi-compact and of finite
type over `k` and is not quasi-separated. Taking the system indexed by a one-point preorder,
the model `W = 𝐀¹_k/𝐙` and `X ⟶ W` the identity gives a good diagram whose only stage image is
`W` itself, so no hypothesis-free statement is available.

The hypothesis under which Stacks 0CP7 produces a good diagram is that `X ⟶ B` be
quasi-separated and of finite type, and that is the hypothesis carried here: the points of
`X_{i'}` of codimension zero are reached from `X` by Stacks 089B, the morphism from the
spectrum of a field reaching such a point is quasi-compact because `X` is quasi-separated, and
condition (5) of Stacks 03JV then supplies a monomorphic representative. Together with the
finiteness of the irreducible components of the quasi-compact schemes étale over `X_{i'}` this
gives reasonableness by Stacks 0BB8, hence decency, and then quasi-separatedness by
Stacks 0BB6. Two variants are offered as well: that `W ⟶ B_i` be quasi-separated, which makes
`X_{i'} ⟶ B_{i'}` quasi-separated and lets Stacks 04ZH, part (2), conclude, and that the points
of `X_{i'}` of codimension zero be represented by monomorphisms from spectra of fields, which
is the third clause of condition (2) of Stacks 0BB9 and is implied by decency of `X_{i'}`.

The route through Stacks 089B needs the stage maps `X ⟶ B_{i'} ×_{B_i} W` to be quasi-compact,
which is `AlgebraicGeometry.Space.GoodDiagram.isQuasiCompact_stageMap`. That lemma — like the
affineness of the projections `B ⟶ B_{i'}` behind it, and like Stacks 0CP9 itself — asks the
index type to be small for the site, so the statements using it live in a section with
`I : Type u` and a hypothesis `Cardinal.mk I < B.cutoff.ord.cof`. The two variants of the
previous paragraph carry neither restriction, which is why they are kept.

## References

* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03WH](https://stacks.math.columbia.edu/tag/03WH)
* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Tag 04CG](https://stacks.math.columbia.edu/tag/04CG)
* [Stacks Project, Tag 04ZH](https://stacks.math.columbia.edu/tag/04ZH)
* [Stacks Project, Tag 04ZK](https://stacks.math.columbia.edu/tag/04ZK)
* [Stacks Project, Tag 06ED](https://stacks.math.columbia.edu/tag/06ED)
* [Stacks Project, Tag 07U2](https://stacks.math.columbia.edu/tag/07U2)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 089B](https://stacks.math.columbia.edu/tag/089B)
* [Stacks Project, Tag 0BB6](https://stacks.math.columbia.edu/tag/0BB6)
* [Stacks Project, Tag 0BB8](https://stacks.math.columbia.edu/tag/0BB8)
* [Stacks Project, Tag 0BB9](https://stacks.math.columbia.edu/tag/0BB9)
* [Stacks Project, Tag 0CP6](https://stacks.math.columbia.edu/tag/0CP6)
* [Stacks Project, Tag 0CP7](https://stacks.math.columbia.edu/tag/0CP7)
* [Stacks Project, Tag 0CP8](https://stacks.math.columbia.edu/tag/0CP8)
* [Stacks Project, Tag 0CP9](https://stacks.math.columbia.edu/tag/0CP9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance (priority := high) hasPullback_presheaf_ImageSystemProperties
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Affine morphisms are quasi-separated -/

/-- **An affine morphism of algebraic spaces over `S` is quasi-separated.** It is separated by
Stacks 0CZ1, and a separated morphism is quasi-separated by Stacks 03KK. -/
theorem isQuasiSeparated_of_isAffineHom (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hf : IsAffineHom B S hS f) : IsQuasiSeparated B S hS f :=
  isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f hF hG hf)

end AlgebraicGeometry.Space

end
