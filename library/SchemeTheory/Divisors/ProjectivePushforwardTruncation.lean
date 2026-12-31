/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ProjectivePushforwardTruncation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentSerreVanishing
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjMapTwistDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import SchemeTheory.ConstructionsOfSchemes.TwistDataFromChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import SchemeTheory.DeRhamCohomology.RegularSequence.GlobalSmulCenter
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.ResolutionOfSurfaces.Blowup.ProjectiveSpaceEmbedding

/-!
# The structure morphism of projective space

The two morphisms from projective space over a ring `R` to `Spec R`, given by the forms of degree
zero and by the constants, agree.

## Main results

* `DCAG.Blowup.projSpaceToSpec_eq_projToSpecCoeff`

## References

* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 03GK](https://stacks.math.columbia.edu/tag/03GK)
* [Stacks Project, Tag 0AG7](https://stacks.math.columbia.edu/tag/0AG7)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.ProjectiveCohomology (polyGrading)

universe u

namespace DCAG.Blowup

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The isomorphism of `R` with the forms of degree zero maps `r` to the constant `r`. -/
theorem gradeZeroEquiv_toRingHom_eq (R : Type u) [CommRing R] (n : ℕ) :
    (AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv (Fin (n + 1)) R).toRingHom =
      (GradedRing.projZeroRingHom' (polyGrading R n)).comp
        (algebraMap R (MvPolynomial (Fin (n + 1)) R)) := by
  refine RingHom.ext fun r ↦ Subtype.ext ?_
  rw [DCAG.AlgebraicGeometry.ProjEulerSequence.coe_projZeroRingHom'_algebraMap R n r,
    show ((AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv (Fin (n + 1)) R).toRingHom r :
        polyGrading R n 0) =
      algebraMap R (polyGrading R n 0) r from rfl,
    SetLike.GradeZero.coe_algebraMap]
  simp [MvPolynomial.algebraMap_eq]

/-- The morphism from projective space to `Spec R` given by the forms of degree zero is that given
by the constants. -/
theorem projSpaceToSpec_eq_projToSpecCoeff (R : Type u) [CommRing R] (n : ℕ) :
    projSpaceToSpec R (n + 1) =
      DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n := by
  rw [projSpaceToSpec, DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff,
    gradeZeroEquiv_toRingHom_eq R n]

end DCAG.Blowup

end
