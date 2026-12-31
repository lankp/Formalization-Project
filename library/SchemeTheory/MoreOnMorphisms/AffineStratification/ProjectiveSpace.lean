/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/AffineStratification/ProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveAbelianSheaves
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasisForAbelianSheaves
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyPresheafSheafification
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.CohomologyOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.Locality.AbelianCohomologySheafOnSections
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationHomology
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PushforwardUnit
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.FullSupport.Basic
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.CohomologyOfSchemes.LerayAffineBase.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.CohomologyOfSchemes.TotalDirectImage.PreimageSectionsVanishing
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import SchemeTheory.CohomologyOfSchemes.UniformVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic

/-!
# The affine stratification number of projective space

## Main results

* `nonempty_proj`: projective space over a nontrivial ring is not empty.

## References

* [Stacks Project, Tag 0F2Z](https://stacks.math.columbia.edu/tag/0F2Z)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.ProjectiveCohomology DCAG.ProjectiveSpace.Cohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-! ### Projective space is nonempty and quasi-compact -/

/-- Projective space over a nontrivial ring is not empty. -/
theorem nonempty_proj (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    Nonempty (Proj (polyGrading R n)) := by
  have : Nontrivial (DCAG.ProjectiveChart.ChartRing R n (0 : Fin (n + 1))) :=
    (DCAG.ProjectiveChart.chartRingEquiv R (0 : Fin (n + 1))).symm.toEquiv.nontrivial
  obtain ⟨x⟩ : Nonempty
      (PrimeSpectrum (DCAG.ProjectiveChart.ChartRing R n (0 : Fin (n + 1)))) := inferInstance
  exact ⟨((Proj.basicOpenIsoSpec (polyGrading R n) (MvPolynomial.X (0 : Fin (n + 1)))
    (DCAG.ProjectiveChart.X_mem_degree_one R 0) one_pos).inv.base x).1⟩

end AlgebraicGeometry
