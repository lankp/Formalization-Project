/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/ReconstructionGluedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Chart
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# Restriction of functions between equal opens

## Main results

* `AlgebraicGeometry.ringPresheaf_map_map_self`; `PresheafOfModules.map_map_eq_self` is the same for
  a module.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The restrictions of a function from an open `A` to an equal open `B` and back compose to the
identity. -/
theorem ringPresheaf_map_map_self {Y : Scheme.{u}} {A B : Y.Opens}
    (f : (op A : (Opens Y)ᵒᵖ) ⟶ op B) (g : (op B : (Opens Y)ᵒᵖ) ⟶ op A)
    (r : Y.presheaf.obj (op A)) : (Y.presheaf.map g) ((Y.presheaf.map f) r) = r := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp,
    show f ≫ g = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rfl

end AlgebraicGeometry
