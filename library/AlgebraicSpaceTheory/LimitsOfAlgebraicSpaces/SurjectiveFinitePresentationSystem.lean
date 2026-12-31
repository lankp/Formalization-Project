/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SurjectiveFinitePresentationSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian

/-!
# Colimits along a final functor

## Main definitions

* `DCAG.DirectedCokernelSystem.isColimitWhiskerLeft`: the restriction of a colimit along a final
  functor is a colimit.

## References

* [Stacks Project, Tag 086Y](https://stacks.math.columbia.edu/tag/086Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' w w' c wC

namespace DCAG.DirectedCokernelSystem

variable {C : Type c} [Category.{wC, c} C]

/-- The restriction of a colimit along a final functor is a colimit. -/
noncomputable def isColimitWhiskerLeft {I : Type v'} [Category.{w', v'} I] {J : Type v}
    [Category.{w, v} J] (r : I ⥤ J) [r.Final] (Q : J ⥤ C) (M : C)
    (q : Q ⟶ (Functor.const J).obj M)
    (hq : IsColimit (Cocone.mk M q)) :
    IsColimit (Cocone.mk M (Functor.whiskerLeft r q)) :=
  (Functor.Final.isColimitWhiskerEquiv r (Cocone.mk M q)).symm hq

end DCAG.DirectedCokernelSystem
