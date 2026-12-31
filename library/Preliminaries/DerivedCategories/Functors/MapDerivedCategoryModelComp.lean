/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryIsIsoOnComplexes
public import Preliminaries.DerivedCategories.Functors.MapDerivedCategoryModel

/-!
# Composites of exact functors on derived categories, on representatives

For exact functors $F$, $G$, $H$ of abelian categories and a natural transformation
$e : G \circ F \to H$, the induced morphism of functors on derived categories is described on
complexes, and so is its effect on a morphism $K \to L[n]$ defined by a morphism of complexes.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryCompHom`: the induced morphism of functors.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryModelIso_hom_comp_compHom`: its value on
  representatives.
* `CategoryTheory.Functor.mapDerivedCategory_map_classHom`: its effect on the morphisms
  $K \to L[n]$ defined by morphisms of complexes.
* `CategoryTheory.Functor.mapDerivedCategoryCompHom_app_Q_comp_factors`: its value on complexes for
  a transformation between two composites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂] [Category C₃]
  [Abelian C₃] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {H : C₁ ⥤ C₃}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (e : F ⋙ G ⟶ H)

/-- For exact functors $F$, $G$, $H$ and a natural transformation $e : G \circ F \to H$, the induced
transformation of functors on derived categories. -/
def mapDerivedCategoryCompHom :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ⟶ H.mapDerivedCategory :=
  (mapDerivedCategoryCompIso F G).hom ≫ e.mapDerivedCategory

/-- `CategoryTheory.Functor.mapDerivedCategoryCompHom` commutes with the shifts. -/
instance instCommShiftMapDerivedCategoryCompHom :
    NatTrans.CommShift (mapDerivedCategoryCompHom e) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((mapDerivedCategoryCompIso F G).hom ≫ e.mapDerivedCategory) ℤ)

/-- If $e$ is an isomorphism, so is the induced morphism of functors. -/
instance instIsIsoMapDerivedCategoryCompHom [IsIso e] : IsIso (mapDerivedCategoryCompHom e) := by
  have : IsIso e.mapDerivedCategory := by
    have := NatTrans.isIso_mapDerivedCategory_app e fun _ ↦ inferInstance
    exact NatIso.isIso_of_isIso_app _
  exact IsIso.comp_isIso' (Iso.isIso_hom _) this

/-- For a natural transformation $e : G \circ F \to H$ and a complex $P$, the morphism of complexes
$G(F(P)) \to H(P)$. -/
def mapHomologicalComplexCompHom (P : CochainComplex C₁ ℤ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj P where
  f i := e.app (P.X i)
  comm' i j _ := (e.naturality (P.d i j)).symm

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] in
/-- In degree $i$ the morphism of complexes $G(F(P)) \to H(P)$ is $e$ at $P^i$. -/
@[simp]
theorem mapHomologicalComplexCompHom_f (P : CochainComplex C₁ ℤ) (i : ℤ) :
    (mapHomologicalComplexCompHom e P).f i = e.app (P.X i) :=
  rfl

/-- For a complex $P$ representing $K$, the morphism $G(F(K)) \to H(K)$ induced by $e$ is the class
of the morphism of complexes $G(F(P)) \to H(P)$. -/
theorem mapDerivedCategoryModelIso_hom_comp_compHom {P : CochainComplex C₁ ℤ}
    {K : DerivedCategory C₁}
    (eP : DerivedCategory.Q.obj P ≅ K) :
    G.mapDerivedCategory.map (F.mapDerivedCategoryModelIso eP).hom ≫
        (mapDerivedCategoryCompHom e).app K =
      G.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map (mapHomologicalComplexCompHom e P) ≫
          (H.mapDerivedCategoryModelIso eP).hom := by
  have h := (mapDerivedCategoryCompHom e).naturality eP.hom
  have hF := mapDerivedCategoryCompIso_hom_app_Q_obj F G P
  have he := NatTrans.mapDerivedCategory_app_Q_obj e P
  simp only [mapDerivedCategoryModelIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, mapIso_hom,
    map_comp, Category.assoc]
  simp only [Functor.comp_map] at h
  rw [h, mapDerivedCategoryCompHom, NatTrans.comp_app, hF, he]
  have hc : mapHomologicalComplexCompHom e P =
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom.app P ≫
        (NatTrans.mapHomologicalComplex e (ComplexShape.up ℤ)).app P := by
    ext i
    exact (Category.id_comp _).symm
  rw [hc, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
  exact (eq_whisker (G.mapDerivedCategory.map_id _) _).trans (Category.id_comp _)

/-- Let $P$ and $J$ represent $K$ and $L$, and let $f : F(P) \to F(J)[n]$ and $f' : H(P) \to
H(J)[n]$ be morphisms of complexes which $e : G \circ F \to H$ intertwines.  Then the morphisms
$F(K) \to F(L)[n]$ and $H(K) \to H(L)[n]$ which they define are intertwined by the morphism of
functors induced by $e$. -/
theorem mapDerivedCategory_map_classHom {P J : CochainComplex C₁ ℤ} {K L : DerivedCategory C₁}
    (eP : DerivedCategory.Q.obj P ≅ K) (eJ : DerivedCategory.Q.obj J ≅ L) (n : ℤ)
    (f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)⟦n⟧)
    (f' : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)⟦n⟧)
    (hf : ∀ i : ℤ, G.map (f.f i) ≫ e.app (J.X (i + n)) = e.app (P.X i) ≫ f'.f i) :
    G.mapDerivedCategory.map ((F.mapDerivedCategoryModelIso eP).inv ≫ (DerivedCategory.Q.map f ≫
        (DerivedCategory.Q.commShiftIso n).hom.app _) ≫ (F.mapDerivedCategoryModelIso eJ).hom⟦n⟧') ≫
        (G.mapDerivedCategory.commShiftIso n).hom.app _ ≫
          ((mapDerivedCategoryCompHom e).app L)⟦n⟧' =
      (mapDerivedCategoryCompHom e).app K ≫ (H.mapDerivedCategoryModelIso eP).inv ≫
        (DerivedCategory.Q.map f' ≫ (DerivedCategory.Q.commShiftIso n).hom.app _) ≫
          (H.mapDerivedCategoryModelIso eJ).hom⟦n⟧' := by
  have hP := mapDerivedCategoryModelIso_hom_comp_compHom e eP
  have hJ := congrArg (fun z ↦ z⟦n⟧') (mapDerivedCategoryModelIso_hom_comp_compHom e eJ)
  have hc : (G.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app _ ≫
        (mapHomologicalComplexCompHom e J)⟦n⟧' = mapHomologicalComplexCompHom e P ≫ f' := by
    ext i
    exact (whisker_eq _ (Category.id_comp _)).trans (hf i)
  have hG := NatTrans.shift_app_comm G.mapDerivedCategoryFactors.hom n
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
  have hn := (G.mapDerivedCategory.commShiftIso n).hom.naturality
    (F.mapDerivedCategoryModelIso eJ).hom
  have hf' := G.mapDerivedCategoryFactors.hom.naturality f
  have hQ := (DerivedCategory.Q.commShiftIso n).hom.naturality (mapHomologicalComplexCompHom e J)
  rw [← cancel_epi (G.mapDerivedCategory.map (F.mapDerivedCategoryModelIso eP).hom)]
  rw [reassoc_of% hP, Iso.hom_inv_id_assoc]
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map, Functor.map_comp,
    Category.assoc] at hG hn hJ hQ hf' ⊢
  have hc' := congrArg DerivedCategory.Q.map hc
  simp only [Functor.map_comp] at hc'
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% hn, hJ, reassoc_of% hG, reassoc_of% hf', ← reassoc_of% hQ]
  refine whisker_eq _ ?_
  simpa only [Category.assoc] using eq_whisker hc' _

omit [HasDerivedCategory C₃] [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] in
/-- Let $P$ and $J$ represent $K$ and $L$, and let $f : P \to J[n]$ and $f' : F(P) \to F(J)[n]$ be
morphisms of complexes with $f'^i = F(f^i)$.  Then the image under $F$ of the morphism $K \to L[n]$
which $f$ defines is the morphism $F(K) \to F(L)[n]$ which $f'$ defines. -/
theorem mapDerivedCategory_map_classHom_comp_commShiftIso {P J : CochainComplex C₁ ℤ}
    {K L : DerivedCategory C₁} (eP : DerivedCategory.Q.obj P ≅ K)
    (eJ : DerivedCategory.Q.obj J ≅ L) (n : ℤ) (f : P ⟶ J⟦n⟧)
    (f' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)⟦n⟧)
    (hf : ∀ i : ℤ, F.map (f.f i) = f'.f i) :
    F.mapDerivedCategory.map (eP.inv ≫ (DerivedCategory.Q.map f ≫
        (DerivedCategory.Q.commShiftIso n).hom.app _) ≫ eJ.hom⟦n⟧') ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app _ =
      (F.mapDerivedCategoryModelIso eP).inv ≫
        (DerivedCategory.Q.map f' ≫ (DerivedCategory.Q.commShiftIso n).hom.app _) ≫
          (F.mapDerivedCategoryModelIso eJ).hom⟦n⟧' := by
  have hc : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app _ = f' := by
    ext i
    exact (Category.comp_id _).trans (hf i)
  have hG := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom n J
  have hn := (F.mapDerivedCategory.commShiftIso n).hom.naturality eJ.hom
  have hf' := F.mapDerivedCategoryFactors.hom.naturality f
  have hP : (F.mapDerivedCategoryModelIso eP).inv =
      F.mapDerivedCategory.map eP.inv ≫ F.mapDerivedCategoryFactors.hom.app P := rfl
  have hJ : (F.mapDerivedCategoryModelIso eJ).hom =
      F.mapDerivedCategoryFactors.inv.app J ≫ F.mapDerivedCategory.map eJ.hom := rfl
  have hi : (F.mapDerivedCategoryFactors.hom.app J)⟦n⟧' ≫
      (F.mapDerivedCategoryFactors.inv.app J)⟦n⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact CategoryTheory.Functor.map_id _ _
  rw [hP, hJ, ← hc]
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map, Functor.map_comp,
    Category.assoc] at hG hn hf' ⊢
  rw [hn, ← reassoc_of% hf', ← reassoc_of% hG, reassoc_of% hi]

section Square

variable {A B C D : Type*} [Category A] [Abelian A] [Category B] [Abelian B] [Category C]
  [Abelian C] [Category D] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {E : A ⥤ B} {T' : B ⥤ D} {T : A ⥤ C} {J : C ⥤ D}
  [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  (e : E ⋙ T' ⟶ T ⋙ J)

/-- For a natural transformation $e : T' \circ E \to J \circ T$ and a complex $P$, the morphism of
complexes $T'(E(P)) \to J(T(P))$. -/
def mapHomologicalComplexSquareHom (P : CochainComplex A ℤ) :
    (T'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      (J.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  f i := e.app (P.X i)
  comm' i j _ := (e.naturality (P.d i j)).symm

/-- For exact functors and a natural transformation $e : T' \circ E \to J \circ T$, the morphism
$T'(E(P)) \to J(T(P))$ of the derived category which $e$ induces is the class of the morphism of
complexes `mapHomologicalComplexSquareHom e P`. -/
theorem mapDerivedCategoryCompHom_app_Q_comp_factors (P : CochainComplex A ℤ) :
    (mapDerivedCategoryCompHom e).app (DerivedCategory.Q.obj P) ≫
      (mapDerivedCategoryCompIso T J).inv.app (DerivedCategory.Q.obj P) ≫
        J.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app P) ≫
          J.mapDerivedCategoryFactors.hom.app _ =
    T'.mapDerivedCategory.map (E.mapDerivedCategoryFactors.hom.app P) ≫
      T'.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map (mapHomologicalComplexSquareHom e P) := by
  have h₁ := mapDerivedCategoryCompIso_hom_app_Q_obj E T' P
  have h₂ := mapDerivedCategoryCompIso_hom_app_Q_obj T J P
  have he := NatTrans.mapDerivedCategory_app_Q_obj e P
  let c₁ := (mapHomologicalComplexCompIso (Iso.refl (E ⋙ T')) (ComplexShape.up ℤ)).hom.app P
  let c₂ := (mapHomologicalComplexCompIso (Iso.refl (T ⋙ J)) (ComplexShape.up ℤ)).app P
  have h₃ : (mapDerivedCategoryCompIso T J).inv.app (DerivedCategory.Q.obj P) ≫
        J.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app P) ≫
          J.mapDerivedCategoryFactors.hom.app _ =
      (T ⋙ J).mapDerivedCategoryFactors.hom.app P ≫ DerivedCategory.Q.map c₂.inv := by
    rw [← cancel_epi ((mapDerivedCategoryCompIso T J).hom.app (DerivedCategory.Q.obj P)),
      Iso.hom_inv_id_app_assoc, h₂]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp]
    exact ((congrArg (_ ≫ _ ≫ ·) ((congrArg _ c₂.hom_inv_id).trans
      (DerivedCategory.Q.map_id _))).trans (congrArg (_ ≫ ·) (Category.comp_id _))).symm
  have hc : mapHomologicalComplexSquareHom e P =
      c₁ ≫ (NatTrans.mapHomologicalComplex e (ComplexShape.up ℤ)).app P ≫ c₂.inv := by
    ext i
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h₃, hc, mapDerivedCategoryCompHom, NatTrans.comp_app, h₁, he, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

end Square

end CategoryTheory.Functor
