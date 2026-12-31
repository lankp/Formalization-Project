/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModificationsHenselianLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.TorIndependence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria

/-!
# Base change of morphisms of finite presentation

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_pullback_snd`: the base change of a morphism of
  finite presentation of algebraic spaces is of finite presentation.

## References

* [Stacks Project, Tag 03XL](https://stacks.math.columbia.edu/tag/03XL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The base change of a morphism of finite presentation along a morphism of algebraic spaces
is of finite presentation. -/
theorem isFinitePresentation_pullback_snd {F G Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (k : F ⟶ G)
    (g : Z ⟶ G) (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hZ : IsAlgebraicSpace B S hS Z) (hk : IsFinitePresentation B S hS k) :
    IsFinitePresentation B S hS (pullback.snd k g) := by
  have _hsb := isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS
  refine ⟨?_, isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback k g) hk.2.1,
    isQuasiSeparated_pullbackSnd B S hS g hk.2.2⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := fun ⦃X Y : AlgebraicSpaces B S hS⦄ (φ : X ⟶ Y) ↦
      IsLocallyOfFinitePresentation B S hS φ.hom)
    (isPullback_homMk B S hS hF hZ hG
      (isAlgebraicSpace_pullback B S hS k g hF hZ hG)
      (IsPullback.of_hasPullback k g)) hk.1

end AlgebraicGeometry.Space

end
