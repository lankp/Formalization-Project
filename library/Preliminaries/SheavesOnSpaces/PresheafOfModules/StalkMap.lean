/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/PresheafOfModules/StalkMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# The map on stalks of a morphism of presheaves of modules

## Main definitions

* `AlgebraicGeometry.stalkMapAdd`: the additive map on the stalks at a point.
* `AlgebraicGeometry.stalkMapLinear`: the same map, linear over the stalk of the presheaf of rings.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The additive map on the stalks at `x` given by a morphism of presheaves of modules. -/
noncomputable def stalkMapAdd
    {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (φ : M ⟶ N) (x : X) :
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) →+
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x) :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})).map φ)).hom

/-- The map on the stalks at `x` given by a morphism of presheaves of modules, linear over the
stalk of the presheaf of rings. -/
noncomputable def stalkMapLinear
    {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (φ : M ⟶ N) (x : X) :
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) →ₗ[R.stalk x]
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x) := by
  let ψ := stalkMapAdd M N φ x
  refine { toFun := ψ, map_add' := ψ.map_add, map_smul' := ?_ }
  intro r m
  obtain ⟨Ur, hUr, sr, hsr⟩ := R.exists_germ_eq r
  obtain ⟨Um, hUm, sm, hsm⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) M.presheaf m
  let U : TopologicalSpace.Opens X := Ur ⊓ Um
  let hU : x ∈ U := ⟨hUr, hUm⟩
  let iUr : U ⟶ Ur := homOfLE inf_le_left
  let iUm : U ⟶ Um := homOfLE inf_le_right
  let rU : R.obj (Opposite.op U) := (R.map iUr.op).hom sr
  let mU : M.obj (Opposite.op U) := (M.map iUm.op).hom sm
  have hgr : (R.germ U x hU).hom rU = r := by
    dsimp [rU]
    rw [TopCat.Presheaf.germ_res_apply R iUr x hU sr, hsr]
  have hgm : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf U x hU).hom mU = m := by
    have hmU' : mU = (M.presheaf.map iUm.op).hom sm := rfl
    rw [hmU', TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.presheaf iUm x hU sm,
      hsm]
  rw [← hgr, ← hgm, ← PresheafOfModules.germ_smul M x U hU rU mU]
  have hnat (s : M.obj (Opposite.op U)) :
      ψ ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf U x hU).hom s) =
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) N.presheaf U x hU).hom
          ((φ.app (Opposite.op U)).hom s) := by
    dsimp [ψ, stalkMapAdd]
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply' U x hU
      ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})).map φ) s
  rw [hnat (rU • mU), hnat mU, (φ.app (Opposite.op U)).hom.map_smul rU mU,
    PresheafOfModules.germ_smul N x U hU rU ((φ.app (Opposite.op U)).hom mU), hgr]
  simp

end AlgebraicGeometry
