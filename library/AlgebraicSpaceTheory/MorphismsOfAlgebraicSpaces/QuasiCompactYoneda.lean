/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PolarizedFamiliesForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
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
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Quasi-compact morphisms of representable algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_yoneda_map`: a quasi-compact morphism of schemes is
  quasi-compact as a morphism of algebraic spaces.

## References

* [Stacks Project, Tag 03HD](https://stacks.math.columbia.edu/tag/03HD)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism of algebraic spaces represented by a quasi-compact morphism of schemes is
quasi-compact. -/
theorem isQuasiCompact_yoneda_map {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    (hf : QuasiCompact ((BigFppfOver.toScheme B S hS).map f)) :
    IsQuasiCompact B S hS (yoneda.map f) := by
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have : (MorphismProperty.inverseImage (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    ⟨fun hs hg => MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @QuasiCompact) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS (MorphismProperty.relative_map hf)

end AlgebraicGeometry.Space
