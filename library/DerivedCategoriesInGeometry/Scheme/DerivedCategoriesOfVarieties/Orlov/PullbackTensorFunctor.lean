/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/PullbackTensorFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.CoherentAutoequivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The functor `M ↦ f^*M ⊗^𝐋 ℒ` for an automorphism `f` and an invertible module `ℒ`

Let `f : Y ⟶ X` be an isomorphism of schemes and `ℒ` an invertible `𝒪_Y`-module. The functor
`F'(M) = Lf^*M ⊗^𝐋 ℒ` of [Stacks, Tag 0G27] is
`AlgebraicGeometry.dpull f ⋙ AlgebraicGeometry.dtenR`; this file identifies it with the derived
functor of the exact functor `𝓕 ↦ f^*𝓕 ⊗ ℒ` of modules, so that on modules placed in degree zero it
is `𝓕 ↦ (f^*𝓕 ⊗ ℒ)[0]`, naturally.

* An invertible module is flat: tensoring by it is an equivalence of categories
  (`DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_stacksIsInvertible`), hence exact.
* `- ⊗^𝐋 ℒ[0]` is the derived functor of `- ⊗ ℒ` for flat `ℒ`: `ℒ[0]` is K-flat, so the
  derived tensor product is computed by the total tensor complex, which is `- ⊗ ℒ` applied
  degreewise.
* `Lf^*` is the derived functor of `f^*` because `f`, an isomorphism, is flat.

## Main definitions

* `DCAG.AlgebraicGeometry.DerivedVarieties.Orlov.pullbackDerivedTensorIso`: its identification
  with the derived functor of `𝓕 ↦ f^*𝓕 ⊗ ℒ`.

## References

* [Stacks Project, Tag 0G27](https://stacks.math.columbia.edu/tag/0G27)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.PerfectComplexes
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)
open AlgebraicGeometry.CoherentModuleFunctors RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

/-! ### Exactness -/

/-- **Tensoring by an invertible module is exact**: it is an equivalence of categories. -/
theorem isFlat_of_isInvertible (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) L := by
  have := DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_stacksIsInvertible
    (O := Y.presheaf) (hO := Y.ringCatSheaf.2) L (hL := hL)
  exact (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

end
