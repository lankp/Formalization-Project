/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtensionByZeroQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnit
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.Tags.StacksAttribute

/-!
# The sections of a sheaf of modules are a separated presheaf
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u₁ v₁ w t

namespace DCAG.SheafOfModules

section Separated

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The presheaf of sets of a sheaf of modules is separated. -/
theorem isSeparated_presheaf (N : SheafOfModules.{t} R) :
    Presieve.IsSeparated J (N.val.presheaf ⋙ forget AddCommGrpCat.{t}) :=
  ((isSheaf_iff_isSheaf_of_type ..).1
    ((sheafCompose J (forget AddCommGrpCat.{t})).obj ⟨_, N.isSheaf⟩).2).isSeparated

end Separated

end DCAG.SheafOfModules
