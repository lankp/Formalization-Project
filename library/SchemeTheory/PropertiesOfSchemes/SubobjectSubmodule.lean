/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SubobjectSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Mathlib.CategoryTheory.Subfunctor.Subobject
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak

/-!
# Inclusions of submodules are monomorphisms

## Main results

* `AlgebraicGeometry.Scheme.Modules.mono_submodule_ι`: the inclusion of a submodule of a module on a
  scheme `X` is a monomorphism of `X.Modules`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F K K' : X.Modules}

/-- A monomorphism of sheaves of modules over the structure sheaf of `X` is a monomorphism in
`X.Modules`. -/
lemma mono_of_mono_sheafOfModules (j : K ⟶ F)
    (h : @Mono (SheafOfModules.{u} X.ringCatSheaf) inferInstance K F j) :
    @Mono X.Modules inferInstance K F j :=
  ⟨fun g k hcomp ↦ h.right_cancellation g k hcomp⟩

/-- The inclusion of a submodule of a module on `X` is a monomorphism in `X.Modules`. -/
instance mono_submodule_ι (N : F.Submodule) :
    @Mono X.Modules inferInstance N.toSheafOfModules F N.ι :=
  mono_of_mono_sheafOfModules N.ι (SheafOfModules.Submodule.instMonoι N)

/-- The inclusion of a submodule of a module on `X` is a monomorphism of sheaves of modules. -/
instance mono_submodule_ι' (N : F.Submodule) :
    @Mono (SheafOfModules.{u} X.ringCatSheaf) inferInstance N.toSheafOfModules F N.ι :=
  SheafOfModules.Submodule.instMonoι N

end AlgebraicGeometry.Scheme.Modules
