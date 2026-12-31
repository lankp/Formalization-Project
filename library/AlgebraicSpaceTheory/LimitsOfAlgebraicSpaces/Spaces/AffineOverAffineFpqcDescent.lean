/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverAffineFpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FpqcCovering
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecGlobalFunctionsTerminalIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.ClosedImmersion
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Morphisms of affine algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target`: a morphism
  between affine algebraic spaces is affine.

## References

* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)


/-- A morphism between two affine algebraic spaces is affine. -/
theorem isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target
    {P G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (b : P ⟶ G)
    (hP : IsAffineSpace B S hS P) (hG : IsAffineSpace B S hS G) :
    IsAffineHom B S hS b := by
  obtain ⟨TP, hTP, ⟨e⟩⟩ := hP
  have hb : IsAffineHom B S hS (e.inv ≫ b) :=
    isAffineHom_of_affine_source_of_isAbsolutelySeparated B S hS ⟨TP, hTP⟩ (e.inv ≫ b)
      (isAbsolutelySeparated_of_isAffineSpace B S hS hG)
  have := isAffineHom_comp B S hS e.hom (e.inv ≫ b) (isAffineHom_of_isIso e.hom) hb
  rwa [Iso.hom_inv_id_assoc] at this

end AlgebraicGeometry.Space

end
