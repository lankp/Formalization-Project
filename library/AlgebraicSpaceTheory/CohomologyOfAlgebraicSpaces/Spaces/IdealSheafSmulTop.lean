/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteSurjectiveAffineSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The product of an ideal sheaf with the structure sheaf
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ u₁ u

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{u}}

/-- A sheaf of ideals `I` lies in `I · O`. -/
theorem le_idealSmul_top (I : IdealSubsheaf O) :
    I ≤ idealSmul I (⊤ : (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        O)).Submodule) := by
  intro Z a ha
  have h := smul_mem_idealSmul (N := (⊤ : (SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf O)).Submodule)) I ha
    (m := (1 : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj Z))
    (by rw [DCAG.SheafOfModules.toSubmodule_top]; trivial)
  convert h using 1
  exact (mul_one (show (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj Z from a)).symm

/-- For a sheaf of ideals `I`, `I · O = I`. -/
theorem idealSmul_top_eq (I : IdealSubsheaf O) :
    idealSmul I (⊤ : (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O)).Submodule) =
        I :=
  le_antisymm (idealSmul_le_left I ⊤) (le_idealSmul_top I)

end DCAG.Sites
