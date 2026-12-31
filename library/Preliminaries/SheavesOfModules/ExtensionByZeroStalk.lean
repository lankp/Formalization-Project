/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat

/-!
# Elements of the stalks of a sheaf of modules and extensions by zero

Let `𝒪` be a sheaf of rings on a topological space `X`.  Every element of a stalk `M_y` of a sheaf
of `𝒪`-modules is the image of a canonical element under a morphism `j_!(𝒪|_U) → M`, for an open
neighbourhood `U` of `y` with inclusion `j`.  The canonical element is the one that `j_!(𝒪|_U) → 𝒪`
sends to `1`.

## Main results

* `ExtensionByZeroModules.exists_hom_jShriek_unit_stalk_eq`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 05NI.

## Tags

extension by zero, stalk
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace ExtensionByZeroModules

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The section of `j^*M` over `U` given by a section of `M` over `U`. -/
private noncomputable def sectionOfRestriction (M : SheafOfModules.{u} O) (U : Opens X)
    (s : M.val.obj (op U)) : ((jStar U O).obj M).sections := by
  refine ((jStar U O).obj M).val.sectionsMk
      (fun V => ?_) (fun {V W} hVW => ?_)
  · change M.val.obj (op ((TopCat.Presheaf.imF U).obj V.unop))
    exact M.val.map (homOfLE (imF_le U V.unop)).op s
  · let s' : M.val.presheaf.obj (op U) := s
    change (M.val.presheaf.map ((TopCat.Presheaf.imF U).map hVW.unop).op)
        (M.val.presheaf.map (homOfLE (imF_le U V.unop)).op s') =
      M.val.presheaf.map (homOfLE (imF_le U W.unop)).op s'
    rw [← ConcreteCategory.comp_apply, ← M.val.presheaf.map_comp]
    congr 1

/-- The canonical section of `j_!(𝒪|_U)` over `U`. -/
private noncomputable def unitSection (U : Opens X) :
    ((jShriek U O).obj (SheafOfModules.unit (resRing U O))).val.presheaf.obj
      (op ((TopCat.Presheaf.imF U).obj ⊤)) :=
  (((jShriekAdjunction U O).unit.app (SheafOfModules.unit (resRing U O))).val.app (op ⊤)).hom
    (1 : (resRing U O).obj.obj (op ⊤))

private theorem map_unitSection {M : SheafOfModules.{u} O} {U : Opens X}
    (φ : SheafOfModules.unit (resRing U O) ⟶ (jStar U O).obj M) :
    ((toAb O).map (((jShriekAdjunction U O).homEquiv _ M).symm φ)).app _ (unitSection O U) =
      (φ.val.app (op ⊤)).hom (1 : (resRing U O).obj.obj (op ⊤)) := by
  have h := ((jShriekAdjunction U O).homEquiv _ M).apply_symm_apply φ
  rw [(jShriekAdjunction U O).homEquiv_unit] at h
  exact congr(($(h).val.app (op ⊤)).hom (1 : (resRing U O).obj.obj (op ⊤)))

/-- **Elements of stalks come from extensions by zero.**  For every element `m` of the stalk `M_y`
there are an open neighbourhood `U` of `y`, a morphism `ψ` from `j_!(𝒪|_U)` to `M` and an element
`u` of the stalk of `j_!(𝒪|_U)` that `ψ` sends to `m` and `j_!(𝒪|_U) → 𝒪` sends to `1`. -/
theorem exists_hom_jShriek_unit_stalk_eq (M : SheafOfModules.{u} O) {y : X}
    (m : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ((toAb O).obj M) y)) :
    ∃ (U : Opens X) (_ : y ∈ U) (ψ : (jShriek U O).obj (SheafOfModules.unit (resRing U O)) ⟶ M)
      (u : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((toAb O).obj ((jShriek U O).obj (SheafOfModules.unit (resRing U O)))) y)),
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map ((toAb O).map ψ) u = m ∧
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map ((toAb O).map
        (jShriekUnitToUnit U O)) u = TopCat.Presheaf.germ ((toAb O).obj (SheafOfModules.unit O)) ⊤ y
          trivial (1 : O.obj.obj (op ⊤)) := by
  obtain ⟨U, hy, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ m
  have hy' : y ∈ (TopCat.Presheaf.imF U).obj ⊤ := ⟨⟨y, hy⟩, trivial, rfl⟩
  refine ⟨U, hy, ((jShriekAdjunction U O).homEquiv _ M).symm
    (((jStar U O).obj M).unitHomEquiv.symm (sectionOfRestriction O M U s)),
    TopCat.Presheaf.germ ((toAb O).obj ((jShriek U O).obj (SheafOfModules.unit (resRing U O)))) _ y
      hy' (unitSection O U), ?_, ?_⟩
  · have h : (((toAb O).map (((jShriekAdjunction U O).homEquiv _ M).symm
        (((jStar U O).obj M).unitHomEquiv.symm (sectionOfRestriction O M U s)))).app _
          (unitSection O U) : ((toAb O).obj M).obj _) =
        ((toAb O).obj M).map (homOfLE (imF_le U ⊤)).op s :=
      (map_unitSection O _).trans congr(($(((jStar U O).obj M).unitHomEquiv.apply_symm_apply
        (sectionOfRestriction O M U s))).val (op ⊤))
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply _ y hy' _ _).trans <|
      congr(TopCat.Presheaf.germ ((toAb O).obj M) _ y hy' $h).trans <|
        TopCat.Presheaf.germ_res_apply _ _ y hy' _
  · have h : (((toAb O).map (jShriekUnitToUnit U O)).app _ (unitSection O U) :
        ((toAb O).obj (SheafOfModules.unit O)).obj _) =
        ((toAb O).obj (SheafOfModules.unit O)).map (homOfLE le_top).op
          (1 : O.obj.obj (op ⊤)) := by
      have h' := map_unitSection O (M := SheafOfModules.unit O) (U := U) (𝟙 _)
      have hc : ((jShriekAdjunction U O).homEquiv _ (SheafOfModules.unit O)).symm (𝟙 _) =
        jShriekUnitToUnit U O := (jShriekAdjunction U O).homEquiv_symm_id _
      exact (congr(((toAb O).map $hc.symm).app _ (unitSection O U)).trans h').trans
        (map_one (O.obj.map (homOfLE le_top).op).hom).symm
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply _ y hy' _ _).trans <|
      congr(TopCat.Presheaf.germ ((toAb O).obj (SheafOfModules.unit O)) _ y hy' $h).trans <|
        TopCat.Presheaf.germ_res_apply _ _ y hy' _

end ExtensionByZeroModules
