/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPowerGradedFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.ModulesOnSites.IdealTensorVanishing
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension

/-!
/-!
# The graded pieces of the filtration by powers of an ideal

Let `I` be an ideal sheaf on an algebraic space and `F` a module.  The quotients `IⁿF/Iⁿ⁺¹F` are
annihilated by `I`.

## Main definitions

* `AlgebraicGeometry.Space.idealPowGradedPiece`: the quotient `IⁿF/Iⁿ⁺¹F`.

## Main results

* `AlgebraicGeometry.Space.smul_idealPowGradedPiece_eq_zero`: `I` annihilates it.
-/
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules (globalSmul)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- `Iⁿ⁺¹N = I · (IⁿN)`. -/
theorem idealPowSmul_succ_eq_idealSmul (I : IdealSheaves B S hS X.1 X.2)
    {M : Modules.{u, u} B S hS X.1 X.2} (n : ℕ) (N : M.Submodule) :
    DCAG.Sites.idealPowSmul (M := M) I (n + 1) N =
      DCAG.Sites.idealSmul (M := M) I (DCAG.Sites.idealPowSmul (M := M) I n N) := by
  induction n generalizing N with
  | zero =>
    exact (DCAG.Sites.idealPowSmul_one (M := M) I N).trans
      (congrArg _ (DCAG.Sites.idealPowSmul_zero (M := M) I N).symm)
  | succ n ih =>
    exact (DCAG.Sites.idealPowSmul_succ (M := M) I (n + 1) N).trans ((ih _).trans
      (congrArg _ (DCAG.Sites.idealPowSmul_succ (M := M) I n N).symm))

section Graded

variable (I : IdealSheaves B S hS X.1 X.2) (F : Modules.{u, u} B S hS X.1 X.2)

/-- `I · (IⁿF) = Iⁿ⁺¹F`. -/
theorem idealSmul_idealPowSubmodule (n : ℕ) :
    DCAG.Sites.idealSmul I (idealPowSubmodule I n F) = idealPowSubmodule I (n + 1) F :=
  (idealPowSmul_succ_eq_idealSmul I n ⊤).symm

/-- The quotient `IⁿF/Iⁿ⁺¹F`. -/
abbrev idealPowGradedPiece (n : ℕ) : Modules.{u, u} B S hS X.1 X.2 :=
  cokernel (DCAG.SheafOfModules.Submodule.homOfLE (idealPowSubmodule_succ_le I n F))

/-- The sections of `I` annihilate `IⁿF/Iⁿ⁺¹F`. -/
theorem smul_idealPowGradedPiece_eq_zero (n : ℕ) (W : (SmallEtale B S hS X.1)ᵒᵖ)
    (b : (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj W) (hb : b ∈ I.obj W)
    (g : (idealPowGradedPiece I F n).val.obj W) : b • g = 0 :=
  DCAG.Sites.smul_cokernel_homOfLE_eq_zero (X := smallEtaleRingedSite B S hS X.1 X.2) I
    (idealPowSubmodule_succ_le I n F) (idealSmul_idealPowSubmodule I F n).le W b hb g

end Graded

end AlgebraicGeometry.Space

end
