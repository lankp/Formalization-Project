/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/UnitStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Colimits

/-!
# The stalk of the structure sheaf as a module

## Main definitions

* `AlgebraicGeometry.SheafOfModules.unitStalkAddEquiv`: the stalk of the structure sheaf, as a
  module over itself, is isomorphic to the stalk of the sheaf of rings, as a group.
* `AlgebraicGeometry.SheafOfModules.unitStalkLinearEquiv`: the isomorphism `unitStalkAddEquiv`, as a
  linear one.
* `AlgebraicGeometry.SheafOfModules.unitStalkIso`: the isomorphism `unitStalkAddEquiv` in the
  category of modules over the stalk.

## Main results

* `AlgebraicGeometry.SheafOfModules.unitStalkAddEquiv_germ`: the isomorphism `unitStalkAddEquiv`
  sends germs to germs.
* `AlgebraicGeometry.SheafOfModules.unitStalkAddEquiv_smul`: the isomorphism `unitStalkAddEquiv` is
  linear.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.SheafOfModules

section Stalk

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk of the structure sheaf, as a module over itself, is isomorphic to the stalk of the
sheaf of rings, as a group. -/
def unitStalkAddEquiv :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
        (_root_.SheafOfModules.unit O).val.presheaf x) ≃+
      ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) :=
  (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ O.obj)).symm.addCommGroupIsoToAddEquiv

/-- The isomorphism `unitStalkAddEquiv` sends germs to germs. -/
theorem unitStalkAddEquiv_germ (U : Opens X) (hx : x ∈ U) (r : O.obj.obj (op U)) :
    unitStalkAddEquiv O x
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
          (_root_.SheafOfModules.unit O).val.presheaf U x hx).hom r) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U x hx).hom r := by
  have h := ι_preservesColimitIso_inv (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ O.obj) (op ⟨U, hx⟩)
  exact congrArg (fun q ↦ q.hom r) h

/-- The isomorphism `unitStalkAddEquiv` is linear. -/
theorem unitStalkAddEquiv_smul
    (r : ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))
    (m : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
      (_root_.SheafOfModules.unit O).val.presheaf x)) :
    unitStalkAddEquiv O x (r • m) = r * unitStalkAddEquiv O x m := by
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u})
    (_root_.SheafOfModules.unit O).val.presheaf m
  obtain ⟨V, hxV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) O.obj r
  have hxW : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  rw [← TopCat.Presheaf.germ_res_apply O.obj (homOfLE (inf_le_right : U ⊓ V ≤ V)) x hxW t,
    ← TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u})
      (_root_.SheafOfModules.unit O).val.presheaf (homOfLE (inf_le_left : U ⊓ V ≤ U)) x hxW s]
  refine (congrArg _
    (germ_hom_smul O x (_root_.SheafOfModules.unit O).val (U ⊓ V) hxW _ _).symm).trans ?_
  exact ((unitStalkAddEquiv_germ O x (U ⊓ V) hxW _).trans (map_mul _ _ _)).trans
    (congrArg _ (unitStalkAddEquiv_germ O x (U ⊓ V) hxW _).symm)

/-- The isomorphism `unitStalkAddEquiv`, as a linear one. -/
def unitStalkLinearEquiv :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
        (_root_.SheafOfModules.unit O).val.presheaf x) ≃ₗ[
      ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)]
      ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) where
  __ := unitStalkAddEquiv O x
  map_smul' := unitStalkAddEquiv_smul O x

/-- The isomorphism `unitStalkAddEquiv` in the category of modules over the stalk. -/
def unitStalkIso :
    (stalkFunctor O x).obj (_root_.SheafOfModules.unit O) ≅
      ModuleCat.of (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))
        (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)) :=
  (unitStalkLinearEquiv O x).toModuleIso

end Stalk

end AlgebraicGeometry.SheafOfModules

end
