/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Right adjoints of tensoring with the unit

In a monoidal category `C`, a right adjoint `G` of `- ⊗ 𝟙_ C` is isomorphic to the identity
functor.  When `G` is the value at `𝟙_ C` of an internal Hom, the isomorphism `G (𝟙_ C) ≅ 𝟙_ C`
carries the endomorphism induced by an endomorphism `f` of the unit in the contravariant variable
to `f` itself.

## Main definitions

* `CategoryTheory.MonoidalCategory.tensorUnitRightAdjointIso`: `G ≅ 𝟭 C` for a right adjoint `G` of
  `- ⊗ 𝟙_ C`.

## Main results

* `CategoryTheory.MonoidalCategory.comp_tensorUnitRightAdjointIso_hom_app_unit`: an endomorphism
  `c` of `G (𝟙_ C)` such that `c ▷ 𝟙_ C` and `G (𝟙_ C) ◁ f` agree after the counit corresponds to
  `f`.
* `CategoryTheory.MonoidalCategory.map_op_app_comp_tensorUnitRightAdjointIso_hom_app`: for an
  internal Hom `H`, the isomorphism `H(𝟙_ C, 𝟙_ C) ≅ 𝟙_ C` carries `H(f, 𝟙_ C)` to `f`.
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Conjugating `𝟙_ C ◁ f` by the right unitor of the unit gives `f`. -/
theorem rightUnitor_inv_whiskerLeft_unit_rightUnitor_hom (f : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom = f := by
  rw [← unitors_equal, leftUnitor_naturality, ← unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- If the morphisms `c ▷ 𝟙_ C` and `S ◁ f` agree after a morphism `ev : S ⊗ 𝟙_ C ⟶ 𝟙_ C`, then
`(ρ_ S).inv ≫ ev : S ⟶ 𝟙_ C` intertwines `c` and `f`. -/
theorem comp_rightUnitor_inv_comp_eq {S : C} (ev : S ⊗ 𝟙_ C ⟶ 𝟙_ C) (c : S ⟶ S)
    (f : 𝟙_ C ⟶ 𝟙_ C) (h : c ▷ 𝟙_ C ≫ ev = S ◁ f ≫ ev) :
    c ≫ (ρ_ S).inv ≫ ev = ((ρ_ S).inv ≫ ev) ≫ f :=
  calc c ≫ (ρ_ S).inv ≫ ev
      = (ρ_ S).inv ≫ S ◁ f ≫ ev := by rw [rightUnitor_inv_naturality_assoc, h]
    _ = (ρ_ S).inv ≫ S ◁ f ≫ ((ρ_ S).inv ≫ ev) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
      rw [rightUnitor_naturality, Iso.hom_inv_id_assoc]
    _ = ((ρ_ S).inv ≫ ev) ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom := by
      rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, Category.assoc]
    _ = ((ρ_ S).inv ≫ ev) ≫ f := by
      rw [rightUnitor_inv_whiskerLeft_unit_rightUnitor_hom]

variable {G : C ⥤ C} (adj : tensorRight (𝟙_ C) ⊣ G)

/-- A right adjoint of `- ⊗ 𝟙_ C` is isomorphic to the identity functor: both are right adjoint to
the identity. -/
noncomputable def tensorUnitRightAdjointIso : G ≅ 𝟭 C :=
  (adj.ofNatIsoLeft (rightUnitorNatIso C)).rightAdjointUniq Adjunction.id

/-- The isomorphism `G ≅ 𝟭 C` is, at `Y`, the inverse of the right unitor followed by the
counit. -/
theorem tensorUnitRightAdjointIso_hom_app (Y : C) :
    (tensorUnitRightAdjointIso adj).hom.app Y = (ρ_ (G.obj Y)).inv ≫ adj.counit.app Y := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit (adj.ofNatIsoLeft (rightUnitorNatIso C))
    Adjunction.id Y
  simp only [Adjunction.id_counit, Functor.id_map, NatTrans.id_app, Functor.comp_obj,
    Functor.id_obj, Category.comp_id] at h
  rw [tensorUnitRightAdjointIso, h, ← Adjunction.homEquiv_symm_id,
    Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.homEquiv_symm_id,
    rightUnitorNatIso_inv_app]

/-- Let `G` be right adjoint to `- ⊗ 𝟙_ C`, `f` an endomorphism of `𝟙_ C` and `c` an endomorphism
of `G (𝟙_ C)` such that `c ▷ 𝟙_ C` and `G (𝟙_ C) ◁ f` agree after the counit.  Then the
isomorphism `G (𝟙_ C) ≅ 𝟙_ C` intertwines `c` and `f`. -/
theorem comp_tensorUnitRightAdjointIso_hom_app_unit (c : G.obj (𝟙_ C) ⟶ G.obj (𝟙_ C))
    (f : 𝟙_ C ⟶ 𝟙_ C)
    (h : c ▷ 𝟙_ C ≫ adj.counit.app (𝟙_ C) = G.obj (𝟙_ C) ◁ f ≫ adj.counit.app (𝟙_ C)) :
    c ≫ (tensorUnitRightAdjointIso adj).hom.app (𝟙_ C) =
      (tensorUnitRightAdjointIso adj).hom.app (𝟙_ C) ≫ f := by
  rw [tensorUnitRightAdjointIso_hom_app]
  exact comp_rightUnitor_inv_comp_eq _ c f h

/-- Let `H : Cᵒᵖ ⥤ C ⥤ C` be an internal Hom of a monoidal category `C`: each `H(P, -)` is right
adjoint to `- ⊗ P`, and the adjunctions are dinatural in `P`.  Then the isomorphism
`H(𝟙_ C, 𝟙_ C) ≅ 𝟙_ C` carries `H(f, 𝟙_ C)` to `f`, for every endomorphism `f` of `𝟙_ C`. -/
theorem map_op_app_comp_tensorUnitRightAdjointIso_hom_app {H : Cᵒᵖ ⥤ C ⥤ C}
    (adj : ∀ P : C, tensorRight P ⊣ H.obj (Opposite.op P))
    (hadj : ∀ (A B : C) {P P' : C} (φ : P' ⟶ P) (ψ : A ⟶ (H.obj (Opposite.op P)).obj B),
      ((adj P').homEquiv A B).symm (ψ ≫ (H.map φ.op).app B) =
        A ◁ φ ≫ ((adj P).homEquiv A B).symm ψ)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    (H.map f.op).app (𝟙_ C) ≫ (tensorUnitRightAdjointIso (adj (𝟙_ C))).hom.app (𝟙_ C) =
      (tensorUnitRightAdjointIso (adj (𝟙_ C))).hom.app (𝟙_ C) ≫ f := by
  refine comp_tensorUnitRightAdjointIso_hom_app_unit (adj (𝟙_ C)) _ f ?_
  have h := hadj _ (𝟙_ C) f (𝟙 _)
  rwa [Category.id_comp, Adjunction.homEquiv_symm_id, Adjunction.homEquiv_counit] at h

/-- A form of `map_op_app_comp_tensorUnitRightAdjointIso_hom_app` for a monoidal category whose
tensor product is a given bifunctor `T` and whose unit is a given object `O`, and for an object
`P` isomorphic to `O`: if `H(Q, -)` is right adjoint to `T(-, Q)`, dinaturally in `Q`, then there
is an isomorphism `H(P, O) ≅ P` that carries `H(g, O)` to `g` for every endomorphism `g` of
`P`. -/
theorem exists_iso_map_op_app_comp_hom_eq (T : C ⥤ C ⥤ C) (hT : curriedTensor C = T) (O : C)
    (hO : 𝟙_ C = O) {H : Cᵒᵖ ⥤ C ⥤ C} (adj : ∀ Q : C, T.flip.obj Q ⊣ H.obj (Opposite.op Q))
    (hadj : ∀ (A B : C) {Q Q' : C} (φ : Q' ⟶ Q) (ψ : A ⟶ (H.obj (Opposite.op Q)).obj B),
      ((adj Q').homEquiv A B).symm (ψ ≫ (H.map φ.op).app B) =
        (T.obj A).map φ ≫ ((adj Q).homEquiv A B).symm ψ)
    {P : C} (u : P ≅ O) :
    ∃ v : (H.obj (Opposite.op P)).obj O ≅ P,
      ∀ g : P ⟶ P, (H.map g.op).app O ≫ v.hom = v.hom ≫ g := by
  subst hT hO
  refine ⟨(H.mapIso u.symm.op).app _ ≪≫
    (tensorUnitRightAdjointIso (adj (𝟙_ C))).app (𝟙_ C) ≪≫ u.symm, fun g ↦ ?_⟩
  have h1 : (H.map g.op).app (𝟙_ C) ≫ (H.map u.inv.op).app (𝟙_ C) =
      (H.map u.inv.op).app (𝟙_ C) ≫ (H.map (u.inv ≫ g ≫ u.hom).op).app (𝟙_ C) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 := map_op_app_comp_tensorUnitRightAdjointIso_hom_app adj hadj (u.inv ≫ g ≫ u.hom)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.MonoidalCategory
