/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UnitEndomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.Categories.Preadditive.RetractsOfFiniteFree
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Finite biproducts of sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v₁ u₁

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- Sheaves of modules have finite biproducts. -/
instance (R : Sheaf J RingCat.{u}) : HasFiniteBiproducts (_root_.SheafOfModules.{u} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end DCAG.SheafOfModules
