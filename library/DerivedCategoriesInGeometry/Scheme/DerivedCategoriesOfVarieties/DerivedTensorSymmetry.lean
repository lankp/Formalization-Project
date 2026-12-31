/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/NoDeformations/CaseIKernelVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison

/-!
# The derived tensor product on a ringed space is symmetric

## Main definitions

* `AlgebraicGeometry.derivedTensorSymmIso`: the symmetry `A ⊗^𝐋_𝒪 B ≅ B ⊗^𝐋_𝒪 A`
  ([Stacks, Tag 0FPB]).

## References

* [Stacks Project, Tag 0G0R](https://stacks.math.columbia.edu/tag/0G0R)
* [Stacks Project, Tag 0G03](https://stacks.math.columbia.edu/tag/0G03)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.SheafOfModules.DerivedMonoidal

universe u

attribute [local instance 100000] HasDerivedCategory.standard
attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective

namespace AlgebraicGeometry

/-! ### The symmetry of the derived tensor product -/

section Symmetry

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})

/-- The derived tensor product of [Stacks, Tag 06YU] is symmetric ([Stacks, Tag 0FPB]). -/
def derivedTensorSymmIso (A B : DerivedCategory (Modules R)) :
    ((derivedTensorProductFunctor R).obj A).obj B ≅
      ((derivedTensorProductFunctor R).obj B).obj A :=
  letI := canonicalDerivedMonoidal R
  letI := canonicalDerivedSymmetric R
  β_ A B

end Symmetry

end AlgebraicGeometry
