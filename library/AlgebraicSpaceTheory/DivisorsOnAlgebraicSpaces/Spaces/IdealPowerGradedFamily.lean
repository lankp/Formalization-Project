/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPowerGradedFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Basic
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.ModulesOnSites.AdicQuotientModuleTower
public import Preliminaries.ModulesOnSites.IdealTensorVanishing
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru

/-!
# The graded pieces `IⁿF/Iⁿ⁺¹F` as a commuting family

Let `X` be an algebraic space, `I ⊆ 𝒪_X` a sheaf of ideals and `F` an `𝒪_X`-module.  Global
functions `a₁, …, a_r` of `X` lying in `I` act on the graded pieces `IⁿF/Iⁿ⁺¹F` by maps of degree
one which commute: a `DCAG.CommutingFamily`, the shape of the graded module
`⊕ₙ IⁿF/Iⁿ⁺¹F` over the polynomial ring in the `aᵢ`.  When the `aᵢ` generate `I` on the affine
étale charts of `X`, this family is generated in degree `0`.

This is the graded module `⊕ 𝔪ⁿℱ/𝔪ⁿ⁺¹ℱ` of the proof of Stacks 0D39, which "is generated in
degree zero" over `Gr_𝔪(A)`; the generators of `𝔪` act through the structure morphism.

## Main definitions

* `AlgebraicGeometry.Space.idealPowGradedPiece`: `IⁿF/Iⁿ⁺¹F`.

## Main results

* `AlgebraicGeometry.Space.idealPowSmul_succ_eq_idealSmul`: `Iⁿ⁺¹ N = I (Iⁿ N)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules (globalSmul)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **`Iⁿ⁺¹ N = I · (Iⁿ N)`**, the factor of the ideal split off on the left; the base
`DCAG.Sites.idealPowSmul_succ` splits it off on the right. -/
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

/-! ### The graded pieces and the commuting family -/

section Graded

variable (I : IdealSheaves B S hS X.1 X.2) (F : Modules.{u, u} B S hS X.1 X.2)

/-- `I (Iⁿ F) = Iⁿ⁺¹ F`. -/
theorem idealSmul_idealPowSubmodule (n : ℕ) :
    DCAG.Sites.idealSmul I (idealPowSubmodule I n F) = idealPowSubmodule I (n + 1) F :=
  (idealPowSmul_succ_eq_idealSmul I n ⊤).symm

/-- **The graded piece `IⁿF/Iⁿ⁺¹F`.** -/
abbrev idealPowGradedPiece (n : ℕ) : Modules.{u, u} B S hS X.1 X.2 :=
  cokernel (DCAG.SheafOfModules.Submodule.homOfLE (idealPowSubmodule_succ_le I n F))

/-- **The sections of `I` kill the graded pieces.** -/
theorem smul_idealPowGradedPiece_eq_zero (n : ℕ) (W : (SmallEtale B S hS X.1)ᵒᵖ)
    (b : (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj W) (hb : b ∈ I.obj W)
    (g : (idealPowGradedPiece I F n).val.obj W) : b • g = 0 :=
  DCAG.Sites.smul_cokernel_homOfLE_eq_zero (X := smallEtaleRingedSite B S hS X.1 X.2) I
    (idealPowSubmodule_succ_le I n F) (idealSmul_idealPowSubmodule I F n).le W b hb g

end Graded

end AlgebraicGeometry.Space

end
