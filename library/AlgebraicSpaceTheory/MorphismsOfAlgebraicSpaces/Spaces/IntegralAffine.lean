/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationInUniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage

/-!
# Integral morphisms of algebraic spaces are affine

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isIntegralHom`: an integral morphism of algebraic spaces
  is affine.

## References

* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- An integral morphism of algebraic spaces is affine. -/
theorem isAffineHom_of_isIntegralHom {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : IsIntegralHom B S hS f) : IsAffineHom B S hS f := by
  refine (isAffineHom_iff_holdsOnAffineBaseChange f).2 fun Z hZ g ↦ ?_
  obtain ⟨W, p, q, hpb, hW, hp⟩ := hf Z hZ g
  exact ⟨W, p, q, hpb, hW, hp.toIsAffineHom⟩

end AlgebraicGeometry.Space

end
