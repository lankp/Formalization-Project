/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/UniqueCompTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.UniqueCompApp

/-!
# The transpose of the comparison of two composite left adjoints

Let `δ : Si ⋙ U ≅ V ⋙ Ei` be a natural isomorphism between composites of right adjoints. The two
composite left adjoints `Ef ⋙ B` and `Fu ⋙ Sf` are isomorphic. The transpose under `adjB` of the
isomorphism `B (Ef K) ⟶ Sf (Fu K)` is computed from the units of `adjF` and `adjS`, from `δ` and
from the counit of `adjE`.

## Main results

* `CategoryTheory.Adjunction.unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app`: the
  transpose of the comparison
* `CategoryTheory.Adjunction.eq_comp_of_transpose_value`: an equation between morphisms out of a
  left adjoint, from their transposes -/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

/-- If `lhs = Ef.map gg ≫ sl ≫ qcc`, `gg = qg`, `Ef.map qg ≫ sl = ih ≫ ql` and `ql ≫ qcc = w`, then
`lhs = ih ≫ w`. -/
theorem map_comp_eq_comp_of_chain {A' B' : Type*} [Category* A'] [Category* B'] (Ef : A' ⥤ B')
    {a₀ a₂ : A'} {k P₁ d : B'} {lhs : Ef.obj a₀ ⟶ d} {gg qg : a₀ ⟶ a₂}
    {sl : Ef.obj a₂ ⟶ P₁} {qcc : P₁ ⟶ d} {ih : Ef.obj a₀ ⟶ k} {ql : k ⟶ P₁} {w : k ⟶ d}
    (h7 : lhs = Ef.map gg ≫ sl ≫ qcc) (h8 : gg = qg)
    (h9 : Ef.map qg ≫ sl = ih ≫ ql) (hfin : ql ≫ qcc = w) :
    lhs = ih ≫ w := by
  rw [h7, h8, ← Category.assoc, h9, Category.assoc, hfin]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₁' C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₁'] [Category* C₂]
  {Ef : C₀ ⥤ C₁'} {Ei : C₁' ⥤ C₀} {B : C₁' ⥤ C₂} {V : C₂ ⥤ C₁'}
  {Fu : C₀ ⥤ C₁} {U : C₁ ⥤ C₀} {Sf : C₁ ⥤ C₂} {Si : C₂ ⥤ C₁}

/-- The transpose under `adjB` of the comparison `B (Ef K) ⟶ Sf (Fu K)` is `Ef` of the unit of
`adjF` at `K`, followed by `U` of the unit of `adjS`, by `δ` and by the counit of `adjE`. -/
theorem unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app
    (adjE : Ef ⊣ Ei) (adjB : B ⊣ V) (adjF : Fu ⊣ U) (adjS : Sf ⊣ Si)
    (δ : Si ⋙ U ≅ V ⋙ Ei) (K : C₀) :
    adjB.unit.app (Ef.obj K) ≫
        V.map (((adjE.comp adjB).leftAdjointUniq
          ((adjF.comp adjS).ofNatIsoRight δ)).hom.app K) =
      Ef.map (adjF.unit.app K ≫ U.map (adjS.unit.app (Fu.obj K)) ≫
          δ.hom.app (Sf.obj (Fu.obj K))) ≫
        adjE.counit.app (V.obj (Sf.obj (Fu.obj K))) := by
  have key : ∀ (Z : C₂) (θ : Ef.obj K ⟶ V.obj Z),
      adjB.unit.app (Ef.obj K) ≫ V.map (B.map θ ≫ adjB.counit.app Z) = θ := fun Z θ ↦ by
    simp
  rw [leftAdjointUniq_comp_ofNatIsoRight_hom_app, show
      B.map (Ef.map (adjF.unit.app K)) ≫
          B.map (Ef.map (U.map (adjS.unit.app (Fu.obj K)))) ≫
            B.map (Ef.map (δ.hom.app (Sf.obj (Fu.obj K)))) ≫
              B.map (adjE.counit.app (V.obj (Sf.obj (Fu.obj K)))) ≫
                adjB.counit.app (Sf.obj (Fu.obj K)) =
        B.map (Ef.map (adjF.unit.app K ≫ U.map (adjS.unit.app (Fu.obj K)) ≫
              δ.hom.app (Sf.obj (Fu.obj K))) ≫
            adjE.counit.app (V.obj (Sf.obj (Fu.obj K)))) ≫
          adjB.counit.app (Sf.obj (Fu.obj K)) from by
      simp only [Functor.map_comp, Category.assoc]]
  exact key _ _

/-- The transpose under `adjB` of the comparison followed by a morphism `psi` out of `Sf (Fu X)`. -/
theorem unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app_comp
    {C₀ C₁ C₁' C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₁'] [Category* C₂]
    {Fu : C₀ ⥤ C₁} {U : C₁ ⥤ C₀} {B : C₁' ⥤ C₂} {V : C₂ ⥤ C₁'}
    (adjE : C₀ ≌ C₁') (adjS : C₁ ≌ C₂) (adjB : B ⊣ V) (adjF : Fu ⊣ U)
    (δ : adjS.inverse ⋙ U ≅ V ⋙ adjE.inverse) (X : C₀) (W : C₂)
    (psi : adjS.functor.obj (Fu.obj X) ⟶ W) :
    adjB.unit.app (adjE.functor.obj X) ≫
          V.map (((adjE.toAdjunction.comp adjB).leftAdjointUniq
            ((adjF.comp adjS.toAdjunction).ofNatIsoRight δ)).hom.app X) ≫ V.map psi =
      adjE.functor.map (adjF.unit.app X ≫
            U.map (adjS.toAdjunction.unit.app (Fu.obj X) ≫ adjS.inverse.map psi) ≫
          δ.hom.app W) ≫ adjE.counitIso.hom.app (V.obj W) := by
  rw [← Category.assoc, unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app,
    Category.assoc]
  rw [show adjE.toAdjunction.counit.app (V.obj (adjS.functor.obj (Fu.obj X))) ≫ V.map psi =
        adjE.functor.map (adjE.inverse.map (V.map psi)) ≫ adjE.counitIso.hom.app (V.obj W) from
      (adjE.counitIso.hom.naturality (V.map psi)).symm,
    ← Category.assoc, ← Functor.map_comp]
  refine congrArg (fun z ↦ adjE.functor.map z ≫ adjE.counitIso.hom.app (V.obj W)) ?_
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun z ↦ adjF.unit.app X ≫ U.map (adjS.toAdjunction.unit.app (Fu.obj X)) ≫ z)
    (δ.hom.naturality psi).symm

/-- The transpose under `adjB` of the comparison preceded by `B` of the inverse of an isomorphism
`ι` and followed by a morphism of its target. -/
theorem unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app_iso_comp
    {C₀ C₁ C₁' C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₁'] [Category* C₂]
    {Fu : C₀ ⥤ C₁} {U : C₁ ⥤ C₀} {B : C₁' ⥤ C₂} {V : C₂ ⥤ C₁'}
    (adjE : C₀ ≌ C₁') (adjS : C₁ ≌ C₂) (adjB : B ⊣ V) (adjF : Fu ⊣ U)
    (δ : adjS.inverse ⋙ U ≅ V ⋙ adjE.inverse) (X : C₀) {Z : C₁'}
    (ι : adjE.functor.obj X ≅ Z) (W : C₂) (psi : adjS.functor.obj (Fu.obj X) ⟶ W)
    (g : X ⟶ U.obj (adjS.inverse.obj W))
    (hg : g = adjF.unit.app X ≫
      U.map (adjS.toAdjunction.unit.app (Fu.obj X) ≫ adjS.inverse.map psi)) :
    adjB.unit.app Z ≫
          V.map (B.map ι.inv ≫ ((adjE.toAdjunction.comp adjB).leftAdjointUniq
            ((adjF.comp adjS.toAdjunction).ofNatIsoRight δ)).hom.app X ≫ psi) =
      ι.inv ≫ adjE.functor.map (g ≫ δ.hom.app W) ≫ adjE.counitIso.hom.app (V.obj W) := by
  have hn : adjB.unit.app Z ≫ V.map (B.map ι.inv) =
      ι.inv ≫ adjB.unit.app (adjE.functor.obj X) := (adjB.unit.naturality ι.inv).symm
  rw [hg, Functor.map_comp, Functor.map_comp, ← Category.assoc, hn, Category.assoc,
    unit_comp_map_leftAdjointUniq_comp_ofNatIsoRight_hom_app_comp adjE adjS adjB adjF δ X W psi,
    Category.assoc]

/-- Two morphisms out of `Lf X` with the same transpose are equal. -/
theorem eq_of_unit_comp_map_eq {C D : Type*} [Category* C] [Category* D] {Lf : C ⥤ D}
    {Rg : D ⥤ C} (adj : Lf ⊣ Rg) {X : C} {Y : D} {g₁ g₂ : Lf.obj X ⟶ Y}
    (h : adj.unit.app X ≫ Rg.map g₁ = adj.unit.app X ≫ Rg.map g₂) : g₁ = g₂ := by
  refine (adj.homEquiv X Y).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- The transpose of `al ≫ qc` followed by `fh`, from the values `h1` and `h2` of its two factors.
-/
theorem unit_comp_map_comp_iso_hom_eq {C D : Type*} [Category* C] [Category* D]
    {Bf : C ⥤ D} {Vf : D ⥤ C} (adjB : Bf ⊣ Vf)
    {k e d : C} {y z : D} {al : Bf.obj k ⟶ y} {qc : y ⟶ z}
    {qu : k ⟶ e} {fi : e ⟶ Vf.obj y} {qrc : e ⟶ d} (fh : Vf.obj z ≅ d)
    (h1 : adjB.unit.app k ≫ Vf.map al = qu ≫ fi)
    (h2 : fi ≫ Vf.map qc = qrc ≫ fh.inv) :
    (adjB.unit.app k ≫ Vf.map (al ≫ qc)) ≫ fh.hom = qu ≫ qrc := by
  rw [Functor.map_comp, ← Category.assoc (adjB.unit.app k) (Vf.map al) (Vf.map qc), h1,
    Category.assoc qu fi (Vf.map qc), h2, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Two morphisms out of a left adjoint are equal if their transposes, followed by the isomorphism
`fh`, have the same value `w`. -/
theorem eq_comp_of_transpose_value
    {A' B' D' : Type*} [Category* A'] [Category* B'] [Category* D']
    {Bf : B' ⥤ D'} {Vf : D' ⥤ B'} (adjB : Bf ⊣ Vf) (Ef : A' ⥤ B')
    {a₀ a₁ : A'} {k d : B'} {y z : D'}
    {g : Bf.obj k ⟶ z} {al : Bf.obj k ⟶ y} {qc : y ⟶ z}
    (ι : Ef.obj a₀ ≅ k) (fh : Vf.obj z ≅ d)
    {gdh : a₀ ⟶ a₁} {cc : Ef.obj a₁ ⟶ Vf.obj z} {w : k ⟶ d}
    (hA : adjB.unit.app k ≫ Vf.map g = ι.inv ≫ Ef.map gdh ≫ cc)
    (hL : Ef.map gdh ≫ cc ≫ fh.hom = ι.hom ≫ w)
    (hB : (adjB.unit.app k ≫ Vf.map (al ≫ qc)) ≫ fh.hom = w) :
    g = al ≫ qc := by
  have hLv : (ι.inv ≫ Ef.map gdh ≫ cc) ≫ fh.hom = w := by
    rw [Category.assoc, Category.assoc, hL, Iso.inv_hom_id_assoc]
  refine eq_of_unit_comp_map_eq adjB ?_
  rw [hA]
  exact (Iso.cancel_iso_hom_right _ _ fh).mp (hLv.trans hB.symm)

end CategoryTheory.Adjunction

end
