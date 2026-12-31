/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of sheaves of modules on a scheme

## Main definitions

* `AlgebraicGeometry.sectionsOn`: the sections over an open `U`, as an additive functor `X.Modules ⥤
  ModuleCat Γ(X, U)`.
* `AlgebraicGeometry.moduleGlobalSections`: the case `U = ⊤`; it preserves finite limits.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- The functor of sections over an open `U`, with values in the modules over `Γ(X, U)`.  An
abbreviation, so that the instances for `SheafOfModules.evaluation` apply. -/
abbrev sectionsOn (X : Scheme.{u}) (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U)

/-- The functor of sections over an open is additive. -/
instance sectionsOn_additive (X : Scheme.{u}) (U : X.Opens) : (sectionsOn X U).Additive where
  map_add := rfl

/-- The sections functor sends a module to its module of sections over `U`. -/
@[simp] theorem sectionsOn_obj {X : Scheme.{u}} (U : X.Opens) (F : X.Modules) :
    (sectionsOn X U).obj F = ModuleCat.of Γ(X, U) Γ(F, U) := rfl

/-- The sections functor sends a morphism of modules to its action on sections over `U`. -/
@[simp] theorem sectionsOn_map_apply {X : Scheme.{u}} (U : X.Opens) {F G : X.Modules} (φ : F ⟶ G)
    (x : Γ(F, U)) : ((sectionsOn X U).map φ).hom x = φ.app U x := rfl

/-- The functor of global sections, with values in the modules over `Γ(X, ⊤)`.  An abbreviation, so
that the instances for `SheafOfModules.evaluation` apply. -/
abbrev moduleGlobalSections (X : Scheme.{u}) : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  SheafOfModules.evaluation X.ringCatSheaf (op ⊤)

/-- The functor of global sections is additive. -/
instance moduleGlobalSections_additive (X : Scheme.{u}) :
    (moduleGlobalSections X).Additive where

/-- The functor of global sections preserves finite limits. -/
instance moduleGlobalSections_preservesFiniteLimits (X : Scheme.{u}) :
    CategoryTheory.Limits.PreservesFiniteLimits (moduleGlobalSections X) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)))

end AlgebraicGeometry
