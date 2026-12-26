/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Transposes of morphisms along mates

For a square of functors with adjunctions along two parallel sides, a natural transformation of left
adjoints corresponds to its mate.  If it intertwines two morphisms out of the left adjoints, then
its mate intertwines their transposes.

## Main results

* `CategoryTheory.Adjunction.map_homEquiv_comp_mateEquiv_app`: transposes and mates.
* `CategoryTheory.Adjunction.leftAdjointUniq_inv_app_comp_map_counit`: the comparison of two
  composite left adjoints of the same functor, followed by a counit.

## Tags

adjunction, mate
-/

public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {M M' X X' : Type*} [Category M] [Category M'] [Category X] [Category X']
  {T : M ⥤ X} {Γ : X ⥤ M} {T' : M' ⥤ X'} {Γ' : X' ⥤ M'} {J : X ⥤ X'} {P : X' ⥤ X}
  {L : M ⥤ M'} {R : M' ⥤ M} (t : T ⊣ Γ) (t' : T' ⊣ Γ') (r : J ⊣ P) (e : L ⊣ R)
  (π : P ⋙ Γ ≅ Γ' ⋙ R)

/-- Let `T ⊣ Γ`, `T' ⊣ Γ'`, `J ⊣ P` and `L ⊣ R` be adjunctions with `π : P ⋙ Γ ≅ Γ' ⋙ R`, so that
`T ⋙ J` and `L ⋙ T'` are left adjoint to the same functor.  At `Γ(N)`, the isomorphism
`T'(L(Γ N)) ≅ J(T(Γ N))` followed by `J` of the counit is `T'` of the transpose of
`Γ N ⟶ Γ(P(J N)) ≅ R(Γ'(J N))`, followed by the counit of `T' ⊣ Γ'`. -/
theorem leftAdjointUniq_inv_app_comp_map_counit (N : X) :
    (leftAdjointUniq (t.comp r) ((e.comp t').ofNatIsoRight π.symm)).inv.app (Γ.obj N) ≫
        J.map (t.counit.app N) =
      T'.map ((e.homEquiv _ _).symm (Γ.map (r.unit.app N) ≫ π.hom.app (J.obj N))) ≫
        t'.counit.app (J.obj N) := by
  let B := (e.comp t').ofNatIsoRight π.symm
  let x := (e.homEquiv _ _).symm (Γ.map (r.unit.app N) ≫ π.hom.app (J.obj N))
  have hB : B.homEquiv _ _ (T'.map x ≫ t'.counit.app (J.obj N)) = Γ.map (r.unit.app N) := by
    refine (homEquiv_ofNatIsoRight_apply _ _ _).trans ?_
    rw [comp_homEquiv]
    refine (congrArg (fun z ↦ e.homEquiv _ _ z ≫ π.inv.app _)
      ((t'.homEquiv_counit _ _ x).symm ▸ Equiv.apply_symm_apply _ x)).trans ?_
    refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
    simp
  have hA : (t.comp r).homEquiv _ _ (J.map (t.counit.app N)) = Γ.map (r.unit.app N) := by
    have h1 := congrArg Γ.map (r.unit.naturality (t.counit.app N))
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at h1
    simp only [homEquiv_unit, comp_unit_app, Functor.comp_map, Category.assoc]
    exact (congrArg (_ ≫ ·) h1.symm).trans (right_triangle_components_assoc t N _)
  apply (B.homEquiv _ _).injective
  refine Eq.trans ?_ (hA.trans hB.symm)
  rw [homEquiv_unit, homEquiv_unit, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ _) (unit_leftAdjointUniq_hom_app B (t.comp r) _)

/-- Let `φ : L ⋙ T' ⟶ T ⋙ J` with mate `Γ ⋙ L ⟶ J ⋙ Γ'`.  If `x : T(A) ⟶ E` and `x' : T'(A') ⟶ J(E)`
correspond to each other through `φ` and `c : L(A) ⟶ A'`, then so do their transposes through the
mate. -/
theorem map_homEquiv_comp_mateEquiv_app (φ : L ⋙ T' ⟶ T ⋙ J) {A : M} {E : X} {A' : M'}
    (x : T.obj A ⟶ E) (c : L.obj A ⟶ A') (x' : T'.obj A' ⟶ J.obj E)
    (h : φ.app A ≫ J.map x = T'.map c ≫ x') :
    L.map (t.homEquiv _ _ x) ≫ (mateEquiv t t' (TwoSquare.mk _ _ _ _ φ)).app E =
      c ≫ t'.homEquiv _ _ x' := by
  have h1 := congrArg (t'.homEquiv _ _) h
  rw [homEquiv_naturality_left] at h1
  rw [← h1]
  set y := t.homEquiv _ _ x
  have h2 := t'.unit.naturality (L.map y)
  have h3 := congrArg Γ'.map (φ.naturality y)
  have h4 : T.map y ≫ t.counit.app E = x := (t.homEquiv_counit _ _ y).symm.trans
    (Equiv.symm_apply_apply _ x)
  have h5 := congrArg (fun z ↦ Γ'.map (J.map z)) h4
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp] at h2 h3 h5
  rw [mateEquiv_apply, homEquiv_unit, Functor.map_comp, ← h5]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    Category.id_comp, Category.comp_id]
  rw [reassoc_of% h2, reassoc_of% h3]

end CategoryTheory.Adjunction
