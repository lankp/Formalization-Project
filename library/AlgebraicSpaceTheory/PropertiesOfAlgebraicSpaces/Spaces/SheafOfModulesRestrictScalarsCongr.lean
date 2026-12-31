/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfModulesRestrictScalarsCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Restriction of scalars along equal morphisms of sheaves of rings

## Main definitions

* `SheafOfModules.restrictScalarsCongr`: the isomorphism between the restrictions of scalars along
  two equal morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

universe v v' u u'

namespace SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{u}}

/-- The restrictions of scalars along two equal morphisms of sheaves of rings are isomorphic, by the
identity on sections. -/
def restrictScalarsCongr {α β : R ⟶ R'} (e : α = β) :
    restrictScalars.{v} α ≅ restrictScalars.{v} β :=
  NatIso.ofComponents (fun M ↦ (fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (ModuleCat.restrictScalarsCongr (by subst e; rfl)).app _)
      fun _ _ _ ↦ by subst e; rfl)) fun _ ↦ by subst e; rfl

/-- The isomorphism `restrictScalarsCongr` is the identity on sections. -/
@[simp]
lemma restrictScalarsCongr_hom_app_val_app {α β : R ⟶ R'} (e : α = β)
    (M : SheafOfModules.{v} R') (U : Cᵒᵖ) (x : ((restrictScalars.{v} α).obj M).val.obj U) :
    ((restrictScalarsCongr.{v} e).hom.app M).val.app U x = x := rfl

/-- The inverse of `restrictScalarsCongr` is the identity on sections. -/
@[simp]
lemma restrictScalarsCongr_inv_app_val_app {α β : R ⟶ R'} (e : α = β)
    (M : SheafOfModules.{v} R') (U : Cᵒᵖ) (x : ((restrictScalars.{v} β).obj M).val.obj U) :
    ((restrictScalarsCongr.{v} e).inv.app M).val.app U x = x := rfl

end SheafOfModules

end
