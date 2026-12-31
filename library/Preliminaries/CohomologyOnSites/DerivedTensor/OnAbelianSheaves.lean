/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/OnAbelianSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.SitesAndSheaves.WeaklyContractible

/-!
# Additivity of the tensor product of modules on a small site

The tensor product of sheaves of modules over a sheaf of commutative rings on a small site is
additive in each variable. These are local instances, which the derived tensor product
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` asks for.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The tensor product bifunctor `⊗_O` on sheaves of modules is additive. -/
local instance sheafTensorAdditiveLocal : (sheafTensor.{u, u, u, u, u} R).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} R

/-- Tensoring on the left with a fixed sheaf of modules `X` is an additive functor. -/
local instance sheafTensorObjAdditiveLocal (X : SheafOfModules.{u} (ringSheaf R)) :
    ((sheafTensor.{u, u, u, u, u} R).obj X).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} R X

end DCAG.SheafOfModules.Tensor

end
