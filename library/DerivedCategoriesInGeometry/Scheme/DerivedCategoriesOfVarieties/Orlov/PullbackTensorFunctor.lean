/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/PullbackTensorFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.InvertibleStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Invertible modules on a scheme are flat

## Main results

* `DCAG.AlgebraicGeometry.DerivedVarieties.Orlov.isFlat_of_isInvertible`: an invertible module on a
  scheme is flat.

## References

* [Stacks Project, Tag 0G27](https://stacks.math.columbia.edu/tag/0G27)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.PerfectComplexes
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

/-! ### Exactness -/

/-- An invertible module on a scheme is flat. -/
theorem isFlat_of_isInvertible (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) L :=
  DCAG.SheafOfModules.isFlat_of_isInvertible (X := Y.toRingedSpace) L hL

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

end
