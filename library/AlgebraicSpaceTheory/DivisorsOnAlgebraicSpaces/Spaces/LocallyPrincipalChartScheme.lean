/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LocallyPrincipalChartScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalChartDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowerBridge
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Functoriality
public import SchemeTheory.ConstructionsOfSchemes.BlowUpSeparatedInput.Basic
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.Divisors.BlowUpChartCover.Cartier
public import SchemeTheory.Divisors.CartierAffineLocalConverse.Basic
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FlatPullbackStalk
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen
public import SchemeTheory.PropertiesOfSchemes.ClosedSubschemeQuotient
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# Affine étale charts on which a locally principal closed subspace is principal

## Main results

* `AlgebraicGeometry.Space.exists_affine_chart_definingIdealAt_eq_span`: every point of an étale
  chart lifts to an affine étale chart over it on which the ideal of a locally principal closed
  subspace is principal.

## References

* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- Let `Z` be a locally principal closed subspace of `X`.  Every point `x` of an étale chart `T` is
the image of a point of an affine étale chart `W` over `T` on which the ideal of `Z` is principal
(Stacks 083B(1)). -/
theorem exists_affine_chart_definingIdealAt_eq_span (hZ : IsLocallyPrincipal B S hS X Z)
    (T : SmallEtale B S hS X.1) (x : (BigFppfOver.toScheme B S hS).obj T.1.left) :
    ∃ (W : SmallEtale B S hS X.1) (m : W ⟶ T),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) ∧
      ∃ y : (BigFppfOver.toScheme B S hS).obj W.1.left,
        ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS X.1).map m)) y = x ∧
        ∃ a, definingIdealAt B S hS X Z (op W) = Ideal.span {a} := by
  obtain ⟨SU, hSU⟩ := hZ T
  obtain ⟨W₁, m₁, hm₁, x₁, hx₁⟩ := exists_mem_sieve_scheme_point B S hS X.1 T SU.2 x
  obtain ⟨W, ι, hWaff, y, hy⟩ := exists_affine_chart_at B S hS X.1 W₁ x₁
  obtain ⟨σ, ⟨e⟩⟩ := hSU W₁ m₁ hm₁
  obtain ⟨a, -, ha⟩ :=
    exists_eq_span_definingIdealAt_of_generatingSections B S hS X Z W hWaff
      (DCAG.SheafOfModules.generatingSectionsOverMap _ ι σ) e
  refine ⟨W, ι ≫ m₁, hWaff, y, ?_, a, ha⟩
  rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hy, hx₁]

end AlgebraicGeometry.Space

end
