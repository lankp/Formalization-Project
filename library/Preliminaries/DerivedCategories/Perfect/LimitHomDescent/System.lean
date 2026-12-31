/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/LimitHomDescent/System.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# The derived category of modules on a scheme

## Main definitions

* `DCAG.LimitHomDescent.DMod X`: the derived category of sheaves of modules on the ringed space of a
  scheme `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

/-- The derived category of sheaves of modules on the ringed space of a scheme `X`. -/
abbrev DCAG.LimitHomDescent.DMod (X : Scheme.{u}) :=
  @DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) _ _
    (HasDerivedCategory.standard _)

end
