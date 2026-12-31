/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.MixedUniverseTensor

/-!
# Raising the universe of a presheaf of modules to its own universe

## Main definitions

* `PresheafOfModules.uliftSectionsSelfIso`: raising the universe of the sections of a presheaf of
  modules by a universe in which they lie gives an isomorphic presheaf.
-/

@[expose] public section

open CategoryTheory

universe u

namespace PresheafOfModules

/-- Raising the universe of the sections of a presheaf of modules `P` by a universe in which they
lie gives a presheaf isomorphic to `P`. -/
noncomputable def uliftSectionsSelfIso {C : Type*} [Category C]
    {R₀ : Cᵒᵖ ⥤ RingCat.{u}} (P : PresheafOfModules.{u} R₀) :
    P.uliftSections.{u} ≅ P :=
  isoMk (fun X ↦ (ULift.moduleEquiv (R := R₀.obj X) (M := P.obj X)).toModuleIso)
    (by intro X Y f; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

end PresheafOfModules

end
