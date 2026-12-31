/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/QuasiAffineClosedInFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionQuasiAffineTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Morphisms of schemes of finite presentation as morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_yoneda_map`: a morphism of schemes of finite
  presentation is of finite presentation as a morphism of algebraic spaces.

## References

* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of schemes of finite presentation is of finite presentation as a morphism of
algebraic spaces. -/
theorem isFinitePresentation_yoneda_map {a b : BigFppfOver B S hS} (p : a ⟶ b)
    (hp : FinitePresentation ((BigFppfOver.toScheme B S hS).map p)) :
    IsFinitePresentation B S hS (yoneda.map p) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget p).2
      (FinitePresentation.locallyOfFinitePresentation hp)
  · exact isQuasiCompact_of_presheaf_quasiCompact B S hS
      ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
        @AlgebraicGeometry.QuasiCompact.{u} p).2
        (FinitePresentation.quasiCompact hp))
  · exact (isQuasiSeparated_yoneda_map_iff B S hS p).2 (FinitePresentation.quasiSeparated hp)

end AlgebraicGeometry.Space
