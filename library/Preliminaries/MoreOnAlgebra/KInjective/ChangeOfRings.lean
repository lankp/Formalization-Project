/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KInjective/ChangeOfRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Coextension of scalars for complexes of modules

For a ring homomorphism `R → S` the functor `Hom_R(S, -)` from `R`-modules to `S`-modules is
additive, and so it applies to complexes.

## Main definitions

* `coextendComplex`: coextension of scalars for cochain complexes.
-/

@[expose] public section

open CategoryTheory

universe u₁ u₂ v

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)

/-- Coextension of scalars is additive. -/
instance coextendScalars_additive :
    (ModuleCat.coextendScalars.{u₁, u₂, max v u₂} f).Additive where
  map_add := rfl

/-- Coextension of scalars `Hom_R(S, -)` in each degree of a cochain complex. -/
noncomputable def coextendComplex :
    CochainComplex (ModuleCat.{max v u₂} R) ℤ ⥤ CochainComplex (ModuleCat.{max v u₂} S) ℤ :=
  (ModuleCat.coextendScalars.{u₁, u₂, max v u₂} f).mapHomologicalComplex _
