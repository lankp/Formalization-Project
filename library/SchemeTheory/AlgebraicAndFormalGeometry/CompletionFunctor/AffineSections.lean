/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple

/-!
# The modules of sections of a sheaf of modules
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  sectionsModuleΓPresheaf

/-- The sections `Γ(M, U)` of a sheaf of `X.ringCatSheaf`-modules are a module over `Γ(X, U)`. -/
local instance sectionsModuleΓSheafPresheaf {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : X.Opens) :
    Module Γ(X, U) Γ(M, U) :=
  (M.val.obj (op U)).isModule

/-- The sections on `U` of the presheaf of a sheaf of `X.ringCatSheaf`-modules are a module over
`Γ(X, U)`. -/
local instance sectionsModuleΓSheafVal {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : X.Opens) :
    Module Γ(X, U) (M.val.obj (op U)) :=
  (M.val.obj (op U)).isModule

end DCAG.Algebraization
