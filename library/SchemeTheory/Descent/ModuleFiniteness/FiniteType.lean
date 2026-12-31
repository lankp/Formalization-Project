/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleFiniteness/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent

/-!
# Modules of finite type and isomorphisms

`AlgebraicGeometry.isFiniteType_of_iso`: a module isomorphic to one of finite type is of finite
type.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory

/-- A module isomorphic to a module of finite type is of finite type. -/
lemma isFiniteType_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : M.IsFiniteType) : N.IsFiniteType :=
  have := h
  DCAG.SheafOfModules.isFiniteType_of_iso.{u} e

end AlgebraicGeometry
