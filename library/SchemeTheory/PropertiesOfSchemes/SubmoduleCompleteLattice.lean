/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SubmoduleCompleteLattice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The complete lattice of submodules of a module on a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice`: the submodules of a module on a
  scheme `X` form a complete lattice.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The submodules of a module on a scheme form a complete lattice. -/
@[instance_reducible]
def submoduleCompleteLattice {X : Scheme.{u}} {M : X.Modules} : CompleteLattice M.Submodule :=
  SheafOfModules.Submodule.instCompleteLattice

end AlgebraicGeometry.Scheme.Modules
