/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralSchemeCoverDenseCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImmersionFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticImageDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RangeOfMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The morphism to the scheme-theoretic image of a quasi-compact morphism

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_toSchemeTheoreticImage`: the morphism from the source of a
  quasi-compact morphism to its scheme-theoretic image is quasi-compact.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {U Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The morphism from the source of a quasi-compact morphism to its scheme-theoretic image is
quasi-compact. -/
theorem isQuasiCompact_toSchemeTheoreticImage (f : U ⟶ Y) (hq : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS (toSchemeTheoreticImage B S hS f) := by
  have hmono : Mono (schemeTheoreticImageSubfunctor B S hS f).ι := inferInstance
  have hsq : IsPullback (𝟙 U) (toSchemeTheoreticImage B S hS f)
      (toSchemeTheoreticImage B S hS f ≫ (schemeTheoreticImageSubfunctor B S hS f).ι)
      (schemeTheoreticImageSubfunctor B S hS f).ι :=
    IsPullback.of_horiz_isIso_mono (CommSq.mk (by rw [Category.id_comp]))
  rw [toSchemeTheoreticImage_ι] at hsq
  exact isQuasiCompact_of_isPullback B S hS hsq hq

end AlgebraicGeometry.Space

end
