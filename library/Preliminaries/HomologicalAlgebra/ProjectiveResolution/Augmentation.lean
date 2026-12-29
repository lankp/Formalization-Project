/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.HomologicalAlgebra.ProjectiveResolution.LeftDerived

/-!
# The augmentation of a projective resolution under an additive functor

Let `P` be a projective resolution of `X`, `F` an additive functor between abelian categories and
`e : F X ⟶ Y` a morphism.  The augmentation of `P` induces a morphism from `F` applied termwise to
the cochain complex of `P` to `Y` in degree zero.  Its effect on `H⁰` is the canonical morphism
`H₀(F P) ⟶ F X` followed by `e`.

## Main definitions

* `CategoryTheory.ProjectiveResolution.mapAugmentation`: the morphism to `Y[0]`.

## Main results

* `CategoryTheory.ProjectiveResolution.homologyMap_mapAugmentation`: its effect on `H⁰`.
-/

@[expose] public section

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory.ProjectiveResolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] {X : C}
  (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive] {Y : D} (e : F.obj X ⟶ Y)

/-- For a projective resolution `P` of `X`, an additive functor `F` and a morphism `e : F X ⟶ Y`,
the morphism from `F` applied to the cochain complex of `P` to `Y` in degree zero induced by the
augmentation. -/
def mapAugmentation :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex ⟶
      (HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj Y :=
  (F.mapHomologicalComplex (ComplexShape.up ℤ)).map P.π' ≫
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X ≫
      (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map e

/-- The diagram chase in the proof of `mapAugmentation_f_zero`. -/
private lemma mapAugmentation_f_zero_diagram {𝒟 : Type*} [Category* 𝒟] {A B B' G Z : 𝒟} (a : A ⟶ B)
    (b : B ⟶ G) (c : G ⟶ B') (c' : B' ⟶ G) (d : G ⟶ Z) (q : A ⟶ G) (w₁ : a ≫ b = q)
    (w₂ : c ≫ c' = 𝟙 _) : a ≫ (b ≫ c) ≫ c' ≫ d = q ≫ d := by
  rw [assoc, reassoc_of% w₁, reassoc_of% w₂]

/-- In degree zero, the morphism from `F(P)` to `Y` placed in degree zero is `F` applied to the
augmentation `P₀ ⟶ X`, followed by `e : F X ⟶ Y`, up to the identifications of the terms in degree
zero. -/
lemma mapAugmentation_f_zero :
    (P.mapAugmentation F e).f 0 = F.map ((P.cochainComplexXIso 0 0).hom ≫ P.π.f 0) ≫ e ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv := by
  have h : ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app
      X).f 0 = F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj X)).inv :=
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) 0 X
  have hπ₀ : P.π'.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom =
      (P.cochainComplexXIso 0 0).hom ≫ P.π.f 0 :=
    (congrArg (· ≫ _) P.π'_f_zero).trans ((assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (comp_id _)))))
  have hπ : F.map (P.π'.f 0) ≫
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom =
        F.map ((P.cochainComplexXIso 0 0).hom ≫ P.π.f 0) :=
    (F.map_comp _ _).symm.trans (congrArg F.map hπ₀)
  have hs : ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map e).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj X)).hom ≫ e ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 e
  exact (congrArg₂ (fun u v ↦ F.map (P.π'.f 0) ≫ u ≫ v) h hs).trans
    (mapAugmentation_f_zero_diagram _ _ _ _ _ _ hπ (Iso.inv_hom_id _))

/-- The diagram chase in the proof of `homologyMap_mapAugmentation`. -/
private lemma homologyMap_mapAugmentation_diagram {𝒟 : Type*} [Category* 𝒟] {A B G : 𝒟} (u : A ⟶ B)
    (v : B ⟶ G) (w : G ⟶ A) (z : A ⟶ G) (q : B ⟶ A) (w₁ : u ≫ q = 𝟙 _) (w₂ : q = v ≫ w)
    (w₃ : w ≫ z = 𝟙 _) : u ≫ v = z := by
  rw [← comp_id v, ← w₃, ← assoc v, ← w₂, reassoc_of% w₁]

/-- The diagram chase in the proof of `homologyMap_mapAugmentation`. -/
private lemma homologyMap_mapAugmentation_diagram2 {𝒟 : Type*} [Category* 𝒟]
    {Z H Z₂ H₂ I I₂ Z₃ H₃ I₃ Z₄ H₄ I₄ T W : 𝒟} (π : Z ⟶ H) (Hb : H ⟶ H₂) (Zb : Z ⟶ Z₂)
    (π₂ : Z₂ ⟶ H₂) (s : H₂ ⟶ T) (j : Z ⟶ I) (j₂ : Z₂ ⟶ I₂) (b₀ : I ⟶ I₂) (x₂ : I₂ ⟶ T) (Hi : H ⟶ H₃)
    (Zi : Z ⟶ Z₃) (π₃ : Z₃ ⟶ H₃) (E : H₃ ⟶ H₄) (Ez : Z₃ ⟶ Z₄) (π₄ : Z₄ ⟶ H₄) (h₀ : H₄ ⟶ W)
    (j₄ : Z₄ ⟶ I₄) (p : I₄ ⟶ W) (j₃ : Z₃ ⟶ I₃) (x₃ : I₃ ⟶ I₄) (i₀ : I ⟶ I₃) (x : I ⟶ I₄) (e : W ⟶ T)
    (w₁ : π ≫ Hb = Zb ≫ π₂) (w₂ : π₂ ≫ s = j₂ ≫ x₂) (w₃ : Zb ≫ j₂ = j ≫ b₀)
    (w₄ : b₀ ≫ x₂ = (x ≫ p) ≫ e) (w₅ : π ≫ Hi = Zi ≫ π₃) (w₆ : π₃ ≫ E = Ez ≫ π₄)
    (w₇ : π₄ ≫ h₀ = j₄ ≫ p) (w₈ : Ez ≫ j₄ = j₃ ≫ x₃) (w₉ : Zi ≫ j₃ = j ≫ i₀) (w₁₀ : i₀ ≫ x₃ = x) :
    π ≫ Hb ≫ s = π ≫ Hi ≫ E ≫ h₀ ≫ e := by
  rw [reassoc_of% w₁, w₂, reassoc_of% w₃, w₄, reassoc_of% w₅, reassoc_of% w₆, reassoc_of% w₇,
    reassoc_of% w₈, reassoc_of% w₉, reassoc_of% w₁₀, assoc]

/-- On `H⁰`, the morphism `F P ⟶ Y[0]` is `H₀(F P) ⟶ F X` followed by `e : F X ⟶ Y`. -/
lemma homologyMap_mapAugmentation :
    HomologicalComplex.homologyMap (P.mapAugmentation F e) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Y).hom =
      HomologicalComplex.homologyMap (HomologicalComplex.mapHomologicalComplexExtendIso F
          P.complex ComplexShape.embeddingDownNat).inv 0 ≫
        (((F.mapHomologicalComplex _).obj P.complex).extendHomologyIso
          ComplexShape.embeddingDownNat (j := 0) (j' := 0) rfl).hom ≫
        P.homologyZeroToObj F ≫ e := by
  let e₀ := ComplexShape.embeddingDownNat
  let L := (F.mapHomologicalComplex _).obj P.complex
  let i := (HomologicalComplex.mapHomologicalComplexExtendIso F P.complex e₀).inv
  let b := P.mapAugmentation F e
  have hb : b.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom =
      F.map ((P.cochainComplexXIso 0 0).hom ≫ P.π.f 0) ≫ e :=
    (congrArg (· ≫ _) (P.mapAugmentation_f_zero F e)).trans ((assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (comp_id _)))))
  have hi : i.f 0 ≫ (L.extendXIso e₀ (i := 0) (i' := 0) rfl).hom =
      F.map (P.cochainComplexXIso 0 0).hom := by
    have h := HomologicalComplex.mapHomologicalComplexExtendIso_hom_f F P.complex e₀
      (i := 0) (i' := 0) rfl
    have h' : i.f 0 ≫ (HomologicalComplex.mapHomologicalComplexExtendIso F P.complex e₀).hom.f 0 =
        𝟙 _ := (HomologicalComplex.comp_f _ _ _).symm.trans
          (HomologicalComplex.congr_hom (Iso.inv_hom_id _) 0)
    have hx : F.map (P.cochainComplexXIso 0 0).inv ≫ F.map (P.cochainComplexXIso 0 0).hom =
        𝟙 _ := by
      rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
    exact homologyMap_mapAugmentation_diagram _ _ _ _ _ h' h hx
  have hs := (HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom
    (ComplexShape.up ℤ) 0 Y).trans (HomologicalComplex.singleObjCyclesSelfIso_hom _ _ _)
  refine (cancel_epi (HomologicalComplex.homologyπ _ 0)).1 ?_
  exact homologyMap_mapAugmentation_diagram2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (HomologicalComplex.homologyπ_naturality b 0) hs (HomologicalComplex.cyclesMap_i b 0)
    (hb.trans (congrArg (· ≫ e) (F.map_comp _ _))) (HomologicalComplex.homologyπ_naturality i 0)
    (HomologicalComplex.homologyπ_extendHomologyIso_hom L e₀ _)
    (P.homologyπ_comp_homologyZeroToObj F)
    (HomologicalComplex.extendCyclesIso_hom_iCycles L e₀ _)
    (HomologicalComplex.cyclesMap_i i 0) hi

end CategoryTheory.ProjectiveResolution
