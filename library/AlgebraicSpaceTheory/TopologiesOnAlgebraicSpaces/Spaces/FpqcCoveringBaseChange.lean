/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcCoveringBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# Base change of fpqc coverings of algebraic spaces

Fpqc coverings of algebraic spaces are stable under base change.

## Main results

* `AlgebraicGeometry.Space.isFpqcCovering_pullback`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03MR
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

/-- **Stacks 03MR, part (3).** The base change of an fpqc covering of an algebraic space along a
morphism of algebraic spaces is an fpqc covering. -/
@[stacks 03MR "part (3): base change"]
theorem isFpqcCovering_pullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {Y X : AlgebraicSpaces B S hS} {Yi : I → AlgebraicSpaces B S hS}
    (g : ∀ i, Yi i ⟶ Y) (f : X ⟶ Y)
    (hg : IsFpqcCovering B S hS (fun i ↦ (g i).hom)) :
    IsFpqcCovering B S hS (fun i ↦ pullback.snd (g i).hom f.hom) := by
  refine ⟨fun i ↦ (isFlat_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS (g i) f) (hg.1 i), fun T h ↦ ?_⟩
  obtain ⟨U, hUfinite, hUcover, hUfactor⟩ := hg.2 T (h ≫ f.hom)
  refine ⟨U, hUfinite, hUcover, fun j ↦ ?_⟩
  obtain ⟨i, a, ha⟩ := hUfactor j
  exact ⟨i, pullback.lift a (yoneda.map ((BigAffineFppf.inclusion B S hS).map (U.f j)) ≫ h)
    (by simpa [Category.assoc] using ha), pullback.lift_snd _ _ _⟩

end AlgebraicGeometry.Space

end
