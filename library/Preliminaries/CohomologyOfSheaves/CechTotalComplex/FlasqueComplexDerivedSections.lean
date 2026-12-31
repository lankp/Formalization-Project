/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/FlasqueComplexDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AcyclicCoveringComputesDerivedSections
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Cohomology of flasque modules

## Main results

* `DCAG.Cech.Flasque.isZero_rightDerived_evaluation_of_isFlasque`: a flasque sheaf of modules has no
  higher cohomology over any open subset.

## References

* [Stacks Project, Tag 09SY](https://stacks.math.columbia.edu/tag/09SY)
* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
* [Stacks Project, Tag 0FKV](https://stacks.math.columbia.edu/tag/0FKV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u

namespace DCAG.Cech.Flasque

variable (X : TopCat.{u})

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- A flasque sheaf of modules has no higher cohomology over any open subset. See also
[EGA 0_III, 12.1.7], [SGA 2, Expose I, 2.12] and [SGA 4, Expose V, 4.6]. -/
theorem isZero_rightDerived_evaluation_of_isFlasque
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X)
    (A : SheafOfModules.{u} R)
    (hA : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj A))
    (i : ℕ) (hi : 0 < i) :
    IsZero (((SheafOfModules.evaluation.{u} R (op V)).rightDerived i).obj A) :=
  (CategoryTheory.rightAcyclic_iff_isZero_rightDerived
    (SheafOfModules.evaluation.{u} R (op V)) A).1
    (DCAG.Cohomology.FlasqueAcyclic.rightAcyclic_evaluation_of_isFlasque R A V hA) i hi

end DCAG.Cech.Flasque

end
