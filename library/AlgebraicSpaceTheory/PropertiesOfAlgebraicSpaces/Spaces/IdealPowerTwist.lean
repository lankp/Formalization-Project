/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPowerTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru

/-!
# The power `I⁰M` of an ideal sheaf

For a sheaf of ideals `I` of an algebraic space `X` and an `𝒪_X`-module `M`, the inclusion
`I⁰M ⟶ M` is an isomorphism; its inverse is `idealPowZeroSection`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

section

variable (I : IdealSheaves B S hS X.1 X.2) (M : Modules.{u, u} B S hS X.1 X.2)

/-- The inclusion of `I⁰ M = M` has a section. -/
def idealPowZeroSection : M ⟶ (idealPowSubmodule I 0 M).toSheafOfModules :=
  (idealPowSubmodule I 0 M).factorThru (𝟙 M) fun W y ↦ by
    rw [idealPowSubmodule_zero]
    exact DCAG.SheafOfModules.mem_top_obj y

/-- The section `idealPowZeroSection` composed with the inclusion `I⁰ M ⟶ M` is the identity of
`M`. -/
@[reassoc (attr := simp)]
theorem idealPowZeroSection_ι : idealPowZeroSection I M ≫ (idealPowSubmodule I 0 M).ι = 𝟙 M :=
  (idealPowSubmodule I 0 M).factorThru_ι _ _

/-- The inclusion `I⁰ M ⟶ M` composed with `idealPowZeroSection` is the identity of `I⁰ M`. -/
theorem ι_idealPowZeroSection :
    (idealPowSubmodule I 0 M).ι ≫ idealPowZeroSection I M = 𝟙 _ := by
  rw [← cancel_mono (idealPowSubmodule I 0 M).ι, Category.assoc, idealPowZeroSection_ι,
    Category.comp_id, Category.id_comp]

end

end AlgebraicGeometry.Space
