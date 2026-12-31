/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupCentreCartier.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupEquivalenceRelationClosed
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
import Preliminaries.SheavesOfModules.StalkExactness
import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
import SchemeTheory.Divisors.ClassifyingMorphism
import SchemeTheory.Divisors.ReesSituationComparison
import SchemeTheory.LocalCohomology.LowDegree
import SchemeTheory.LocalCohomology.UniformCohomologyBound
import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects

/-!
# The exceptional divisor of the blowup of an algebraic space is Cartier

Let `b : X' ⟶ X` be the blowup of an algebraic space in a closed subspace `Z`. The inverse image of
`Z` in `X'` is an effective Cartier divisor.

## Main definitions

* `AlgebraicGeometry.Space.blowUpGlueingData` is the glueing datum of the blowup.

## Main results

* `AlgebraicGeometry.Space.ker_rep_snd_eq_reesChartIdeal`: the ideal sheaf of the inverse image of
  `Z` in the presenting scheme `U` is `𝓘_Z|_U`.
* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_exceptionalDivisor'`: the exceptional divisor
  is an effective Cartier divisor.

## References

* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The ideal sheaf of the centre on the presenting scheme -/

/-- The ideal sheaf of the inverse image of `Z` in the scheme `U` of an étale presentation is the
restriction of the defining ideal sheaf of `Z`. -/
theorem ker_rep_snd_eq_reesChartIdeal (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.obj) (P : Presentation B S hS X.obj X.property) :
    ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd P.toSpace)).ker =
      reesChartIdeal (centreIdeal Z) (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P :=
  ker_rep_snd_eq_idealSheafDataOfChart B S hS X Z (presentationChart P)

/-! ### The inverse image of the centre along the blowup -/

variable {B S hS} {X : AlgebraicSpaces B S hS}
  (Z : ClosedSubspaces B S hS X.obj) (P : Presentation B S hS X.obj X.property)
  (hcU : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcR : B.Contains (reesRelationSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcRR : B.Contains (reesDoubleSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)

/-- The glueing datum of the blowup of `X` in `Z`. -/
def blowUpGlueingData : RelativeProjGlueingData B S hS X.obj X.property :=
  reesGlueingData (centreIdeal Z) (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR
    (isEquivalenceRelation_post_reesProj (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR hcRR)

/-- For a morphism `w : V ⟶ U` to the scheme of an étale presentation, the ideal sheaf of the
inverse image of `Z` in `V` is the inverse image of `𝓘_Z|_U` along `w`. -/
theorem ker_rep_snd_comp_presentation_toSpace {V : BigFppfOver B S hS} (w : V ⟶ P.U) :
    ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd (yoneda.map w ≫ P.toSpace))).ker =
      (reesChartIdeal (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).comap
        ((BigFppfOver.toScheme B S hS).map w) :=
  (schemeKer_snd_comp B S hS Z P.toSpace w).trans
    (congrArg (fun J ↦ J.comap ((BigFppfOver.toScheme B S hS).map w))
      (ker_rep_snd_eq_reesChartIdeal B S hS X Z P))

/-- The inverse image of `Z` along the blowup of `X` in `Z` is an effective Cartier divisor. -/
theorem isPullbackDefined_blowUpAlongHom' :
    IsPullbackDefined B S hS (blowUpAlongHom' Z P hcU hcR hcRR) Z := by
  have hcomp : (blowUpGlueingData Z P hcU hcR hcRR).chart ≫
      (blowUpGlueingData Z P hcU hcR hcRR).toBase =
      yoneda.map (blowUpGlueingData Z P hcU hcR hcRR).projChartHom ≫ P.toSpace :=
    (blowUpGlueingData Z P hcU hcR hcRR).chart_comp_toBase
  have hci : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map
      (Z.2.2.rep.snd (yoneda.map (blowUpGlueingData Z P hcU hcR hcRR).projChartHom ≫
        P.toSpace))) := Z.2.2.property_snd _
  refine isEffectiveCartierDivisor_of_hasEffectiveCartierEtaleCover B S hS _ _
    ⟨(blowUpGlueingData Z P hcU hcR hcRR).projChart, (blowUpGlueingData Z P hcU hcR hcRR).chart,
      isEtale_of_presheaf_etale B S hS (blowUpGlueingData Z P hcU hcR hcRR).chart_etale,
      isSurjective_of_presheafSurjective B S hS _
        (blowUpGlueingData Z P hcU hcR hcRR).chart_surjective, ?_⟩
  have hj : (Z.1.preimage (blowUpAlongHom' Z P hcU hcR hcRR).hom).preimage
        (blowUpGlueingData Z P hcU hcR hcRR).chart =
      Subfunctor.range (yoneda.map (Z.2.2.rep.snd
        (yoneda.map (blowUpGlueingData Z P hcU hcR hcRR).projChartHom ≫ P.toSpace))) := by
    change Z.1.preimage ((blowUpGlueingData Z P hcU hcR hcRR).chart ≫
      (blowUpGlueingData Z P hcU hcR hcRR).toBase) = _
    rw [hcomp]
    exact preimage_eq_range_rep_snd B S hS X Z _
      (yoneda.map (blowUpGlueingData Z P hcU hcR hcRR).projChartHom ≫ P.toSpace)
  exact (isSchemeEffectiveCartierPullback_iff_ker B S hS _ _ _ _ _ _ hj).2
    (ker_rep_snd_comp_presentation_toSpace Z P (blowUpGlueingData Z P hcU hcR hcRR).projChartHom ▸
      DCAG.Blowup.isCartierOver_relativeProjToBase_reesSituation _)

/-- The exceptional divisor of the blowup of `X` in `Z` is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_exceptionalDivisor' :
    IsEffectiveCartierDivisor B S hS (blowUpAlong' Z P hcU hcR hcRR)
      (exceptionalDivisor' Z P hcU hcR hcRR) :=
  isPullbackDefined_blowUpAlongHom' Z P hcU hcR hcRR

end AlgebraicGeometry.Space

end
