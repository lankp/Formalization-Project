/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftGradedModuleBimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedModuleLeftRight
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# Left graded modules and equal degrees
-/

@[expose] public section

open CategoryTheory

universe t a m v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

variable {A : GradedAlgebra.{t, a} R}

namespace LeftGradedModule

variable (M : LeftGradedModule.{t, a, m} A)

/-- The action of a left graded module respects equalities of degrees. -/
theorem smul_congr {i i' n n' : ℤ} (hi : i = i') (hn : n = n') (U : Cᵒᵖ)
    {α : (A.piece i).val.obj U} {α' : (A.piece i').val.obj U} (hα : HEq α α')
    {x : (M.piece n).val.obj U} {x' : (M.piece n').val.obj U} (hx : HEq x x') :
    HEq (M.smul i n U α x) (M.smul i' n' U α' x') := by
  subst hi
  subst hn
  rw [eq_of_heq hα, eq_of_heq hx]

end LeftGradedModule

end SheafOfModules
