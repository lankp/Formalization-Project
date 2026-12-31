/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensorIso/StalkRingComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOnSpaces.ModuleSkyscraper.Basic

/-!
# The two stalks of the structure sheaf of a ringed space

## Main definitions

* `DCAG.PullbackTensorIso.ringCatStalk`: the stalk of the structure sheaf, taken in the category of
  rings.
* `DCAG.PullbackTensorIso.stalkRingIso`: the stalk of the structure sheaf in commutative rings is
  isomorphic to that in rings.
* `DCAG.PullbackTensorIso.stalkRingEquiv`: the isomorphism `stalkRingIso`, as an equivalence of
  rings.
* `DCAG.PullbackTensorIso.stalkRestrictEquiv`: the stalk of a sheaf of modules, with scalars
  restricted along `stalkRingEquiv`, is the stalk as a module over the stalk in commutative rings.

## Main results

* `DCAG.PullbackTensorIso.smul_stalkRingEquiv`: the two stalks of the structure sheaf act on the
  stalk of a sheaf of modules in the same way.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

universe u

namespace DCAG.PullbackTensorIso

variable (Z : RingedSpace.{u, u}) (z : Z.carrier)

/-- The stalk of the structure sheaf, taken in the category of rings. -/
abbrev ringCatStalk : RingCat.{u} :=
  TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Z.carrier)
    (DCAG.SheafOfModules.TensorStalkRingedSpace.O Z) z

/-- The stalk of the structure sheaf in commutative rings is isomorphic to that in rings. -/
def stalkRingIso : (forget₂ CommRingCat.{u} RingCat.{u}).obj
  (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Z z) ≅
    ringCatStalk Z z :=
  preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion z).op ⋙ Z.presheaf)

/-- The isomorphism `stalkRingIso` sends germs to germs. -/
lemma stalkRingIso_hom_germ (U : Opens Z.carrier) (h : z ∈ U) (r : Z.presheaf.obj (op U)) :
    (stalkRingIso Z z).hom.hom (TopCat.Presheaf.germ Z.presheaf U z h r) =
      TopCat.Presheaf.germ (C := RingCat.{u}) (DCAG.SheafOfModules.TensorStalkRingedSpace.O Z) U z
        h r :=
  ConcreteCategory.congr_hom
    (ι_preservesColimitIso_hom (forget₂ CommRingCat.{u} RingCat.{u})
      ((OpenNhds.inclusion z).op ⋙ Z.presheaf) (op ⟨U, h⟩)) r

/-- The isomorphism `stalkRingIso`, as an equivalence of rings. -/
def stalkRingEquiv : DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Z z ≃+* ringCatStalk Z z
  :=
  CategoryTheory.Iso.ringCatIsoToRingEquiv (stalkRingIso Z z)

/-- The isomorphism `stalkRingEquiv` sends germs to germs. -/
@[simp]
lemma stalkRingEquiv_germ (U : Opens Z.carrier) (h : z ∈ U) (r : Z.presheaf.obj (op U)) :
    stalkRingEquiv Z z (TopCat.Presheaf.germ Z.presheaf U z h r) =
      TopCat.Presheaf.germ (C := RingCat.{u}) (DCAG.SheafOfModules.TensorStalkRingedSpace.O Z) U z
        h r :=
  stalkRingIso_hom_germ Z z U h r

variable {Z z}

/-- The two stalks of the structure sheaf act on the stalk of a sheaf of modules in the same way. -/
lemma smul_stalkRingEquiv (M : SheafOfModules.{u}
  (structureSheafRing Z))
    (r : DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Z z) (m :
      DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Z M.val z) :
    stalkRingEquiv Z z r • m = r • m := by
  obtain ⟨U, hU, r₀, hr⟩ := TopCat.Presheaf.exists_germ_eq Z.presheaf r
  obtain ⟨W, hWU, hW, m₀, hm⟩ :=
    TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) M.val.presheaf m hU
  have hrW : TopCat.Presheaf.germ Z.presheaf W z hW (Z.presheaf.map (homOfLE hWU).op r₀) = r :=
    (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hWU) z hW r₀).trans hr
  rw [← hrW, ← hm, stalkRingEquiv_germ]
  exact (AlgebraicGeometry.SheafOfModules.germ_hom_smul
    (structureSheafRing Z) z M.val W hW _ m₀).symm.trans
    (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul Z M.val z W hW _ m₀)

/-- The stalk of a sheaf of modules, with scalars restricted along `stalkRingEquiv`, is the stalk as
a module over the stalk in commutative rings. -/
def stalkRestrictEquiv (M : SheafOfModules.{u}
  (structureSheafRing Z)) :
    (ModuleCat.restrictScalars (stalkRingEquiv Z z).toRingHom).obj
        (DCAG.ModuleSkyscraper.stalkMod (structureSheafRing Z) z M) ≃ₗ[
      DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Z z]
        DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Z M.val z :=
  AddEquiv.toLinearEquiv (AddEquiv.refl _) fun r m ↦ smul_stalkRingEquiv M r m

/-- The isomorphism `stalkRestrictEquiv` is the identity on elements. -/
lemma stalkRestrictEquiv_apply (M : SheafOfModules.{u}
  (structureSheafRing Z))
    (m : DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Z M.val z) : stalkRestrictEquiv M m =
      m := rfl

end DCAG.PullbackTensorIso
