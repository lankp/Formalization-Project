/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechCohomologyIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison

/-!
# Čech cohomology and cohomology of quasi-coherent modules

## Main definitions

* `DCAG.Cohomology.CechIso.cechHomologyIsoRightDerived`: for a covering whose finite intersections
  are affine, the isomorphism of the cohomology of a quasi-coherent module with the homology of the
  Čech complex.
* `DCAG.ProjectiveCohomology.cechHomologyIsoRightDerivedTwistingSheaf`: the case of a twisting sheaf
  and the standard covering of the projective space.

## References

* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Cohomology.CechIso

/-- **Stacks 01XD.** For a covering whose finite intersections are affine, the isomorphism of the
cohomology of a quasi-coherent module with the homology of the Čech complex. -/
public noncomputable def cechHomologyIsoRightDerived (X : Scheme.{u}) {I : Type u} (U : X.Opens)
    (Ui : I → X.Opens) (hU : U = ⨆ i, Ui i)
    (haffine : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, Ui (s k)))
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) :
    ((DCAG.Cohomology.sectionsFunctor X U).rightDerived p).obj F ≅
      (cechComplex.{u, u, u, u} U Ui hU F).homology p :=
  have hiso : IsIso ((cechCohomologyToCohomology X.ringCatSheaf U Ui hU (p : ℤ)).app F) :=
    DCAG.Cohomology.Affine.isIso_cechCohomologyToCohomology_of_isAffineOpen X U Ui hU
      haffine F p
  (DCAG.DerivedIndexing.rightDerivedIso (DCAG.Cohomology.sectionsFunctor X U) p).app F ≪≫
    (@asIso _ _ _ _ ((cechCohomologyToCohomology X.ringCatSheaf U Ui hU (p : ℤ)).app F)
      hiso).symm ≪≫
      DCAG.Cohomology.CechSheaf.cechPlusHomologyIso X.ringCatSheaf U Ui hU F p

end DCAG.Cohomology.CechIso

namespace DCAG.ProjectiveCohomology

variable (R : Type u) [CommRing R]

/-- The isomorphism of the cohomology of `𝒪(d)` on `Proj R[T₀, …, Tₙ]` with the homology of the Čech
complex for the standard covering. -/
public noncomputable def cechHomologyIsoRightDerivedTwistingSheaf (n : ℕ) (d : ℤ) (q : ℕ) :
    ((DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived q).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d) ≅
      (cechComplex.{u, u, u, u}
        (⊤ : (AlgebraicGeometry.Proj (polyGrading R n)).Opens)
        (basicOpenXAtUniverse R n) (iSup_basicOpenXAtUniverse_eq_top R n).symm
        (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)).homology q :=
  @DCAG.Cohomology.CechIso.cechHomologyIsoRightDerived
    (AlgebraicGeometry.Proj (polyGrading R n)) _ ⊤ (basicOpenXAtUniverse R n)
    (iSup_basicOpenXAtUniverse_eq_top R n).symm
    (fun r s => isAffineOpen_iInf_basicOpenXAtUniverse R n r s) _
    (isQuasicoherent_twistingSheaf R n d) q

end DCAG.ProjectiveCohomology

end
