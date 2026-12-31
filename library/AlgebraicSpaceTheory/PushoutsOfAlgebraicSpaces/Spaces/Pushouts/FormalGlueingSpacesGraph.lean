/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingSpacesGraph.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine

/-!
# Base change of separated morphisms of presheaves

## Main results

* `AlgebraicGeometry.Space.isSeparated_of_isPullback`: a base change of a separated morphism is
  separated

## References

* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A base change of a separated morphism is separated. -/
theorem isSeparated_of_isPullback {X Y X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : X' ⟶ X} {b : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hpb : IsPullback a b f g)
    (hf : IsSeparated B S hS f) : IsSeparated B S hS b := by
  have hbc := isClosedImmersion_isStableUnderBaseChange B S hS
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.IsStableUnderBaseChange.diagonal
    (P := MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))).of_isPullback hpb hf

namespace FormalGlueingSituation

variable {B S hS}

end FormalGlueingSituation

end AlgebraicGeometry.Space
