/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/ChaoticComparisonMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.SmallRepresentatives
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.Injectives.DerivedCategory.Existence
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# The derived category of sheaves of modules with small morphisms

## Main results

* `DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_isGrothendieckAbelian`: sheaves of
  modules on a site form a Grothendieck abelian category. The universes of the site, the rings and
  the modules are independent.
* `DCAG.ModulesOnACategory.ChaoticComparison.instHasDerivedCategorySheafOfModules`: the model of
  their derived category with morphisms in the universe of the modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.ModulesOnACategory.ChaoticComparison

universe w u v r

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})
  [HasSheafify J AddCommGrpCat.{max u v r w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r w}]

/-- Sheaves of modules on a site form a Grothendieck abelian category. -/
instance sheafOfModules_isGrothendieckAbelian :
    IsGrothendieckAbelian.{max u v r w} (SheafOfModules.{max u v r w} R) :=
  DCAG.SheafOfModules.sheafModulesGrothendieck.{u, v, r, w} J R

/-- The derived category of sheaves of modules, with morphisms in the universe of the modules. -/
instance instHasDerivedCategorySheafOfModules :
    HasDerivedCategory.{max u v r w} (SheafOfModules.{max u v r w} R) :=
  DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

end DCAG.ModulesOnACategory.ChaoticComparison

end
