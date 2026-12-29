/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOfUniversallyClosedSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionCollections
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Preliminaries.Tags.StacksAttribute

/-!
# Characterizing affine algebraic spaces (Stacks 07VS, 07VT)

A surjective morphism of algebraic spaces with affine source has affine target as soon as it
is finite (Stacks 07VS) or, more generally, universally closed (Stacks 07VT). Both follow the
route of the source: the target is separated by Stacks 05Z2 and quasi-compact by Stacks 040W,
the morphism is presented as a directed limit of finite morphisms of finite presentation, and
one late stage of that limit is still affine and surjective onto the target.

## Main definitions

* `AlgebraicGeometry.Space.IntegralFiniteSystem` is a presentation of a morphism of algebraic
  spaces as a directed inverse limit of finite morphisms of finite presentation over its
  target.

## Implementation notes

Both results reduce, by the argument carried out here, to the case of a morphism which is
finite *and of finite presentation*, and that case is an explicit hypothesis of both: it is
the content of the third paragraph of the proof of Stacks 07VS, which runs through Stacks 07SU,
Stacks 07SK, Stacks 084Z, Stacks 07SN and Stacks 07VP. Two further explicit hypotheses supply
the inverse system and the affine stage, namely the conclusions of Stacks 07VR for Stacks 07VS
and of Stacks 09YA for Stacks 07VT, and the conclusion of Stacks 07SQ for both.

No carried hypothesis is the universally quantified form of the conclusion it serves. Stacks
07SQ, Stacks 07VR and Stacks 09YA conclude about inverse systems, not about affineness of a
target. The finite-presentation case is a strict special case of both results: a finite
morphism need not be of finite presentation — the closed immersion cut out by a non-finitely
generated ideal is finite and not of finite presentation — and a universally closed morphism
need not be finite, an integral morphism which is not locally of finite type being universally
closed by Stacks 0415 and not finite by Stacks 0414.

The data of Stacks 07VR and Stacks 09YA is bundled as
`AlgebraicGeometry.Space.IntegralFiniteSystem` rather than written out as an iterated
existential, because every field of it is used: the system supplies the
`AlgebraicGeometry.Space.DescentSituation` that Stacks 07SQ consumes, while the affineness of
its transition morphisms, the quasi-compactness and the quasi-separatedness of its stages are
*not* fields of the presentation and are derived here, from Stacks 081Z, Stacks 06G5 and
Stacks 03DY respectively.

Containment of the terminal scheme in the site, against which the absolute separation
properties of Stacks 03BS are read, is never a hypothesis: `Spec ℤ` has size `ℵ₀` and the
cutoff of a big fppf site is uncountable, which is
`AlgebraicGeometry.BigFppfSite.contains_terminal`.

## References

* [Stacks Project, Tag 040W](https://stacks.math.columbia.edu/tag/040W)
* [Stacks Project, Tag 0414](https://stacks.math.columbia.edu/tag/0414)
* [Stacks Project, Tag 0415](https://stacks.math.columbia.edu/tag/0415)
* [Stacks Project, Tag 05Z2](https://stacks.math.columbia.edu/tag/05Z2)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 07VP](https://stacks.math.columbia.edu/tag/07VP)
* [Stacks Project, Tag 07VR](https://stacks.math.columbia.edu/tag/07VR)
* [Stacks Project, Tag 07VS](https://stacks.math.columbia.edu/tag/07VS)
* [Stacks Project, Tag 07VT](https://stacks.math.columbia.edu/tag/07VT)
* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
* [Stacks Project, Tag 081Z](https://stacks.math.columbia.edu/tag/081Z)
* [Stacks Project, Tag 09YA](https://stacks.math.columbia.edu/tag/09YA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A presentation of a morphism `f : X ⟶ Y` of algebraic spaces over `S` as a directed
inverse limit of finite morphisms of finite presentation over `Y`: a directed system of
algebraic spaces over `Y`, each finite and of finite presentation over it, whose limit is `X`
compatibly with `f`.

This is the shape of the conclusion of Stacks 07VR for a finite morphism and of Stacks 09YA
for an integral one. -/
structure IntegralFiniteSystem {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) where
  /-- The directed index preorder, in the universe of the values of the site's presheaves. -/
  indexType : Type u
  [indexPreorder : Preorder indexType]
  [indexNonempty : Nonempty indexType]
  [indexDirected : IsDirected indexType (· ≤ ·)]
  /-- The inverse system of algebraic spaces over `S`. -/
  diagram : indexTypeᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  /-- The compatible family of morphisms from the stages to the target. -/
  structureMap : diagram ⟶ (Functor.const indexTypeᵒᵖ).obj Y
  /-- The compatible family of morphisms from the source to the stages. -/
  limitCone : (Functor.const indexTypeᵒᵖ).obj X ⟶ diagram
  /-- Every stage recovers `f` from the two families. -/
  compatible : ∀ i, f = limitCone.app i ≫ structureMap.app i
  /-- The source is the limit of the system. -/
  isLimit : IsLimit (Cone.mk X limitCone)
  /-- Every stage is an algebraic space over `S`. -/
  stageAlgebraicSpace : ∀ i, IsAlgebraicSpace B S hS (diagram.obj i)
  /-- Every stage is finite over the target. -/
  stageFinite : ∀ i, IsFinite B S hS (structureMap.app i)
  /-- Every stage is of finite presentation over the target. -/
  stageFinitePresentation : ∀ i, IsFinitePresentation B S hS (structureMap.app i)

end AlgebraicGeometry.Space

end
