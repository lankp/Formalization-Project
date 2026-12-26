/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.UnitEndGlobalSmul
public import StacksFrontier.CategoryTheory.Sites.Modules.GlobalSmulFunctoriality

/-!
# The endomorphisms of the unit module of a sheaf of rings

An endomorphism of the unit module of a sheaf of commutative rings `O` is the multiplication by a
global section (AxiomMath's `Stacks.Cohomology.SiteModules.unitEndEquiv`).  If a ring `R` maps
bijectively to the global sections of `O`, the endomorphisms are the scalars of `R`.

## Main results

* `Stacks.SheafOfModules.bijective_toSpanSingleton_id_unit`
-/

public section

open CategoryTheory

universe u

namespace Stacks.SheafOfModules

open Stacks.Cohomology.SiteModules

/-- If a ring `R` maps bijectively to the global sections of a sheaf of commutative rings `O`, then
the endomorphisms of the unit `O`-module are the scalars of `R`. -/
theorem bijective_toSpanSingleton_id_unit {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{u}) [∀ X : Cᵒᵖ, IsMulCommutative (O.obj.obj X)] {R : Type*} [CommRing R]
    (ψ : R →+* GlobalSectionRing O) (hψ : Function.Bijective ψ) :
    letI := linearOver O ψ
    Function.Bijective (LinearMap.toSpanSingleton R
      (SheafOfModules.unit O ⟶ SheafOfModules.unit O) (𝟙 (SheafOfModules.unit O))) := by
  let _ := linearOver O ψ
  have key : ⇑(LinearMap.toSpanSingleton R (SheafOfModules.unit O ⟶ SheafOfModules.unit O) (𝟙 _)) =
      unitEndEquiv O ∘ ψ :=
    funext fun a ↦ (LinearMap.toSpanSingleton_apply R _ _ a).trans <|
      (linearOver_smul_id O ψ _ a).trans (unitEnd_eq_globalSmul O _).symm
  exact key ▸ (Equiv.bijective _).comp hψ

end Stacks.SheafOfModules
