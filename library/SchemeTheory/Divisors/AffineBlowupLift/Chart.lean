/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBlowupLift/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts

/-!
# The standard charts of the blowup

The standard affine chart of the blowup of an ideal sheaf `I` attached to a section `a` of `I` over
an affine open `U`, as a morphism into the blowup over `U`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineBlowupLift.chartToBlowUp`: the chart.

## Main results

* `DCAG.AlgebraicGeometry.AffineBlowupLift.chartToBlowUp_blowUpToBase`: it lies over `U`.

## References

* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.AffineBlowupLift

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
  (B : Type u) [CommRing B] [Algebra (X.presheaf.obj (.op U.1)) B]

/-- The standard affine chart of the blowup attached to `a`, as a morphism into the blowup: the
standard open of the projective spectrum of the local Rees algebra, included into that spectrum
and then into the blowup through the chart over `U`. -/
noncomputable def chartToBlowUp :
    letI := (reesSituation I).sectionRingGradedRing U.1
    letI := (reesSituation I).sectionRingGradingGradedRing U.1
    (Proj.basicOpen ((reesSituation I).sectionRingGrading U.1)
      (reesDegreeOne I U a).1).toScheme ⟶ blowUp I :=
  letI := (reesSituation I).sectionRingGradedRing U.1
  letI := (reesSituation I).sectionRingGradingGradedRing U.1
  (Proj.basicOpen ((reesSituation I).sectionRingGrading U.1)
      (reesDegreeOne I U a).1).ι ≫
    DCAG.RelativeProj.Situation.relativeProjChart (reesSituation I) U

/-- The chart of the blowup at `a` lies over `U`: composing with the blowup morphism gives the
structure morphism of the chart to `U`, followed by the inclusion of `U`. -/
theorem chartToBlowUp_blowUpToBase :
    letI := (reesSituation I).sectionRingGradedRing U.1
    letI := (reesSituation I).sectionRingGradingGradedRing U.1
    chartToBlowUp I U a ≫ blowUpToBase I =
      (Proj.basicOpen ((reesSituation I).sectionRingGrading U.1)
          (reesDegreeOne I U a).1).ι ≫
        DCAG.RelativeProj.Situation.projInclusionToOpen (reesSituation I) U.1 U.2 ≫ U.1.ι := by
  let := (reesSituation I).sectionRingGradedRing U.1
  let := (reesSituation I).sectionRingGradingGradedRing U.1
  simp only [chartToBlowUp, Category.assoc,
    (DCAG.RelativeProj.Situation.relativeProjChart_isPullback (reesSituation I) U).w]

end DCAG.AlgebraicGeometry.AffineBlowupLift

end
