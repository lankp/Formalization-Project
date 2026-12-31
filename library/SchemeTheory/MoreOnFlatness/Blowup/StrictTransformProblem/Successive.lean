/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/Successive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CommutativeAlgebra.Blowup.SecondCentreFactorization
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AffineBlowupCharts
public import SchemeTheory.Divisors.ChartSectionRing
public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.Divisors.SuccessiveCentre
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.MoreOnFlatness.Blowup.StrictTransformProblem.LocalGlobal
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# Successive strict transforms

## Main results

* `AlgebraicGeometry.StrictTransformProblem.isSolvable_of_transform`: a strict-transform problem is
  solvable if it is solvable after an admissible blowup.

## References

* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace StrictTransformProblem

/-- Let `C` be a centre on `S` of finite presentation with support outside `U`.  If the problem over
the blowup in `C` is solvable, then so is the problem over `S`. -/
theorem isSolvable_of_transform (D : StrictTransformProblem.{u}) (C : D.S.IdealSheafData)
    (hC : FinitePresentation C.subschemeι)
    (hCU : Disjoint (D.U : Set D.S) (C.support : Set D.S))
    (hsol : (D.transform C hC).IsSolvable) : D.IsSolvable := by
  obtain ⟨Z, hZfp, hZU, hZP⟩ := hsol
  obtain ⟨K, hKfp, hKU, hKsupp, ⟨e⟩⟩ := DCAG.Blowup.exists_centre_of_successive
    D.U C hC hCU Z hZfp hZU
  obtain ⟨k, hk, ⟨hkF⟩⟩ := exists_strictTransformBlowUpModule_iso_comp D.f C K Z hKsupp e D.F
  refine ⟨K, hKfp, hKU, (D.p_strictTransform_iff D.f D.F K).mpr ?_⟩
  exact (D.invariant_under_iso _ _ _ _ k ((Over.forget D.S).mapIso e) hk.symm hkF).mp
    ((D.p_strictTransform_iff (strictTransformToBlowUp D.f C)
      (strictTransformBlowUpModule D.f C D.F) Z).mp hZP)

end StrictTransformProblem

end AlgebraicGeometry
