/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOfUniversallyClosedSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts

/-!
# Morphisms as directed limits of finite morphisms of finite presentation

## Main definitions

* `AlgebraicGeometry.Space.IntegralFiniteSystem`: a presentation of a morphism `X ⟶ Y` of algebraic
  spaces as a directed limit of finite morphisms of finite presentation over `Y`.

## References

* [Stacks Project, Tag 07VR](https://stacks.math.columbia.edu/tag/07VR)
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
compatibly with `f`. -/
structure IntegralFiniteSystem {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) where
  /-- The directed index preorder, in the universe of the values of the site's presheaves. -/
  indexType : Type u
  /-- The preorder on the indices; for `i ≤ j` stage `j` maps to stage `i`. -/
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
