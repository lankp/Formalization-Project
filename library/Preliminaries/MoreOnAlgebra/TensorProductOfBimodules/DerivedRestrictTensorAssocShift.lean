/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexModelsShift
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorAssoc
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorShift

/-!
# Associativity of derived tensor products of bimodules, and shifts

The associativity isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` of
`Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorAssoc` commutes with the
shifts
of `P`.

## Main definitions

* `CochainComplex.ExtendScalars.derivedRestrictTensorAssocIsoLeft`: for objects `Q` and `M`, the
  associativity isomorphism as an isomorphism of functors of `P`.

## Main results

* `CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorAssocIsoLeftHom`: it commutes with
  the shifts.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section Comp

variable {C₁ C₂ D E : Type u} [CommRing C₁] [CommRing C₂] [CommRing D] [CommRing E] (e : E →+* D)
  (i₁ : C₁ →+* D) (i₂ : C₂ →+* D)

/-- The functor `(P, Q) ↦ P ⊗ᴸ_B Q` commutes with the shifts in both variables, with the sign
`(-1) ^ (p * q)`. -/
instance instCommShift₂IntDerivedBimoduleComp : (derivedBimoduleComp e i₁ i₂).CommShift₂Int :=
  inferInstanceAs (((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
    derivedRestrictTensor e i₂).CommShift₂Int)

/-- For a complex `Q`, the canonical morphism from `P ⊗ᴸ_B Q` to the complex `P ⊗_B Q`, natural in
the complex `P`. -/
def derivedBimoduleCompToComplex (Q : CochainComplex (ModuleCat.{u} C₂) ℤ) :
    DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
        (derivedRestrictTensor e i₂).flip.obj (DerivedCategory.Q.obj Q) ⟶
      (mapCochainComplex i₁ ⋙ restrictTensorFunctor e i₂ Q) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (extendScalarsComparison i₁) _ ≫
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (mapCochainComplex i₁) (derivedRestrictTensorToComplex e i₂ Q) ≫
        (Functor.associator _ _ _).inv

/-- The morphism `derivedBimoduleCompToComplex e i₁ i₂ Q` commutes with the shifts. -/
instance instCommShiftDerivedBimoduleCompToComplex (Q : CochainComplex (ModuleCat.{u} C₂) ℤ) :
    NatTrans.CommShift (derivedBimoduleCompToComplex e i₁ i₂ Q) ℤ := by
  dsimp only [derivedBimoduleCompToComplex]
  infer_instance

end Comp

section Assoc

variable {A B C C₁ C₂ E D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing C₁]
  [CommRing C₂] [CommRing E] [CommRing D] {a : A →+* C₁} {j : B →+* C₁} {a' : B →+* C₂}
  {j' : C →+* C₂} {i₁ : C₁ →+* D} {i₂ : C₂ →+* D} {a'' : A →+* E} {j'' : C →+* E} {e : E →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a') (CommRingCat.ofHom j) (CommRingCat.ofHom i₂)
    (CommRingCat.ofHom i₁))
  (ha : i₁.comp a = e.comp a'') (hj : e.comp j'' = i₂.comp j')

/-- For complexes `Q` and `M`, the associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` as
an isomorphism of functors of the complex `P`. -/
def restrictTensorAssocIsoLeft (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)
    (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    restrictTensorFunctor a j (restrictTensor a' j' Q M) ≅
      (mapCochainComplex i₁ ⋙ restrictTensorFunctor e i₂ Q) ⋙ restrictTensorFunctor a'' j'' M :=
  NatIso.ofComponents (fun P ↦ restrictTensorAssocIso hsq ha hj P Q M) fun f ↦ by
    rw [Functor.comp_map, Functor.comp_map, restrictTensorFunctor_map, restrictTensorFunctor_map,
      restrictTensorFunctor_map]
    exact restrictTensorAssocIso_hom_naturality_left hsq ha hj f

/-- The isomorphism `D ⊗_{C₁} P⟦s⟧ ⟶ (D ⊗_{C₁} P)⟦s⟧`. -/
def extendScalarsShift (i₁ : C₁ →+* D) (P : CochainComplex (ModuleCat.{u} C₁) ℤ) (s : ℤ) :
    (mapCochainComplex i₁).obj (P⟦s⟧) ⟶ ((mapCochainComplex i₁).obj P)⟦s⟧ :=
  ((mapCochainComplex i₁).commShiftIso s).hom.app P

/-- The isomorphism `D ⊗_{C₁} P⟦s⟧ ⟶ (D ⊗_{C₁} P)⟦s⟧` sends `1 ⊗ x` to `1 ⊗ x`. -/
lemma extendScalarsShift_f_mk (i₁ : C₁ →+* D) (P : CochainComplex (ModuleCat.{u} C₁) ℤ) (s p : ℤ)
    (x : P.X (p + s)) :
    (extendScalarsShift i₁ P s).f p (ExtendScalars.mk i₁ 1 (show (P⟦s⟧).X p from x)) =
      ExtendScalars.mk i₁ 1 x :=
  rfl

/-- The shift isomorphism of a composite of three functors. -/
private lemma commShiftIso_comp_comp_hom_app {A₁ A₂ A₃ A₄ : Type*} [Category* A₁] [Category* A₂]
    [Category* A₃] [Category* A₄] [HasShift A₁ ℤ] [HasShift A₂ ℤ] [HasShift A₃ ℤ] [HasShift A₄ ℤ]
    (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₃ ⥤ A₄) [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (s : ℤ) (X : A₁) :
    (((F ⋙ G) ⋙ H).commShiftIso s).hom.app X =
      H.map (G.map ((F.commShiftIso s).hom.app X) ≫ (G.commShiftIso s).hom.app (F.obj X)) ≫
        (H.commShiftIso s).hom.app (G.obj (F.obj X)) :=
  (Functor.commShiftIso_comp_hom_app (F ⋙ G) H s X).trans
    (congrArg (fun u ↦ H.map u ≫ _) (Functor.commShiftIso_comp_hom_app F G s X))

variable (P : CochainComplex (ModuleCat.{u} C₁) ℤ) (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)
  (M : CochainComplex (ModuleCat.{u} C) ℤ) (s : ℤ)

/-- The shift isomorphism of the functor `P ↦ (P ⊗_B Q) ⊗_C M`. -/
lemma restrictTensorFunctor_comp_commShiftIso_hom_app :
    (((mapCochainComplex i₁ ⋙ restrictTensorFunctor e i₂ Q) ⋙
        restrictTensorFunctor a'' j'' M).commShiftIso s).hom.app P =
      restrictTensorMap a'' j'' (restrictTensorMap e i₂ (extendScalarsShift i₁ P s) Q ≫
        (restrictTensorShiftIso e i₂ ((mapCochainComplex i₁).obj P) Q s).hom) M ≫
          (restrictTensorShiftIso a'' j'' (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q)
            M s).hom :=
  commShiftIso_comp_comp_hom_app (mapCochainComplex i₁) (restrictTensorFunctor e i₂ Q)
    (restrictTensorFunctor a'' j'' M) s P

/-- The associativity isomorphism of complexes at `P⟦s⟧` and at `P`. -/
lemma restrictTensorShiftIso_hom_comp_assocIso :
    (restrictTensorShiftIso a j P (restrictTensor a' j' Q M) s).hom ≫
        (restrictTensorAssocIso hsq ha hj P Q M).hom⟦s⟧' =
      (restrictTensorAssocIso hsq ha hj (P⟦s⟧) Q M).hom ≫
        restrictTensorMap a'' j'' (restrictTensorMap e i₂ (extendScalarsShift i₁ P s) Q ≫
          (restrictTensorShiftIso e i₂ ((mapCochainComplex i₁).obj P) Q s).hom) M ≫
            (restrictTensorShiftIso a'' j'' (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q)
              M s).hom := by
  let P' := (mapCochainComplex i₁).obj P
  let t := extendScalarsShift i₁ P s
  refine restrictTensor_restrictTensor_hom_ext fun p q r x y m ↦ ?_
  have e₁ := restrictTensorShiftIso_hom_f_mk a j P (restrictTensor a' j' Q M) s p (q + r) _ rfl x
    (restrictTensorMk a' j' Q M q r _ rfl y m)
  have e₂ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q M (p + s) q r (p + q + s) (q + r)
    (p + (q + r) + s) (by lia) rfl (by lia) (by lia) x y m
  have e₃ := restrictTensorAssocIso_hom_f_mk hsq ha hj (P⟦s⟧) Q M p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) x y m
  let w := restrictTensorMk e i₂ ((mapCochainComplex i₁).obj (P⟦s⟧)) Q p q _ rfl
    (ExtendScalars.mk i₁ 1 x) y
  have e₄ := restrictTensorMap_f_mk a'' j'' (restrictTensorMap e i₂ t Q ≫
    (restrictTensorShiftIso e i₂ P' Q s).hom) M (p + q) r _ (add_assoc p q r) w m
  have e₅ := restrictTensorMap_f_mk e i₂ t Q p q _ rfl (ExtendScalars.mk i₁ 1 x) y
  have e₆ := restrictTensorShiftIso_hom_f_mk e i₂ P' Q s p q _ rfl
    (t.f p (ExtendScalars.mk i₁ 1 x)) y
  have e₇ := (congrArg ((restrictTensorShiftIso e i₂ P' Q s).hom.f (p + q)) e₅).trans e₆
  have e₈ := e₄.trans (congrArg (fun z ↦ restrictTensorMk a'' j'' _ M (p + q) r _
    (add_assoc p q r) z m) e₇)
  have e₉ := restrictTensorShiftIso_hom_f_mk a'' j'' (restrictTensor e i₂ P' Q) M s (p + q) r _
    (add_assoc p q r) (restrictTensorMk e i₂ P' Q (p + s) q (p + q + s) (by lia)
      (ExtendScalars.mk i₁ 1 (show P.X (p + s) from x)) y) m
  have l := (congrArg ((restrictTensorAssocIso hsq ha hj P Q M).hom.f _) e₁).trans e₂
  have r₁ := congrArg (restrictTensorMap a'' j'' (restrictTensorMap e i₂ t Q ≫
    (restrictTensorShiftIso e i₂ P' Q s).hom) M |>.f _) e₃
  have r₂ := congrArg ((restrictTensorShiftIso a'' j'' (restrictTensor e i₂ P' Q) M s).hom.f _)
    (r₁.trans e₈)
  exact l.trans (r₂.trans e₉).symm

/-- The associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` of complexes commutes with the
shifts of `P`. -/
instance instCommShiftRestrictTensorAssocIsoLeftHom :
    NatTrans.CommShift (restrictTensorAssocIsoLeft hsq ha hj Q M).hom ℤ where
  shift_comm s := by
    ext P : 2
    have h := restrictTensorFunctor_comp_commShiftIso_hom_app (i₁ := i₁) (i₂ := i₂) (a'' := a'')
      (j'' := j'') (e := e) P Q M s
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, h]
    exact restrictTensorShiftIso_hom_comp_assocIso hsq ha hj P Q M s

/-! ### The derived tensor product -/

variable (a j a' j') in
/-- For complexes `Q` and `M`, the canonical morphism from `P ⊗ᴸ_B (Q ⊗ᴸ_C M)` to
`P ⊗_B (Q ⊗_C M)`, natural in the complex `P`. -/
def derivedRestrictTensorComp₂₃ToComplex :
    DerivedCategory.Q ⋙ (derivedRestrictTensor a j).flip.obj (((derivedRestrictTensor a' j').obj
        (DerivedCategory.Q.obj Q)).obj (DerivedCategory.Q.obj M)) ⟶
      restrictTensorFunctor a j (restrictTensor a' j' Q M) ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft DerivedCategory.Q ((derivedRestrictTensor a j).flip.map
      (derivedRestrictTensorComparisonApp a' j' Q M)) ≫
    derivedRestrictTensorToComplex a j (restrictTensor a' j' Q M)

/-- The morphism `derivedRestrictTensorComp₂₃ToComplex` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComp₂₃ToComplex :
    NatTrans.CommShift (derivedRestrictTensorComp₂₃ToComplex a j a' j' Q M) ℤ := by
  dsimp only [derivedRestrictTensorComp₂₃ToComplex]
  infer_instance

/-- The morphism from `P ⊗ᴸ_B (Q ⊗ᴸ_C M)` to `P ⊗_B (Q ⊗_C M)` natural in `P` has the same
components as the morphism of functors of `P`, `Q` and `M`. -/
lemma derivedRestrictTensorComp₂₃ToComplex_app :
    (derivedRestrictTensorComp₂₃ToComplex a j a' j' Q M).app P =
      (((derivedRestrictTensorComp₂₃Comparison a j a' j').app P).app Q).app M := by
  rw [derivedRestrictTensorComp₂₃Comparison_app_app_app]
  exact congrArg (_ ≫ ·) (derivedRestrictTensorToComplex_app a j P (restrictTensor a' j' Q M))

variable (e i₁ i₂ a'' j'') in
/-- For complexes `Q` and `M`, the canonical morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to
`(P ⊗_B Q) ⊗_C M`, natural in the complex `P`. -/
def derivedRestrictTensorComp₁₂ToComplex :
    DerivedCategory.Q ⋙ ((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
          (derivedRestrictTensor e i₂).flip.obj (DerivedCategory.Q.obj Q)) ⋙
        (derivedRestrictTensor a'' j'').flip.obj (DerivedCategory.Q.obj M) ⟶
      ((mapCochainComplex i₁ ⋙ restrictTensorFunctor e i₂ Q) ⋙ restrictTensorFunctor a'' j'' M) ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedBimoduleCompToComplex e i₁ i₂ Q) _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _
      (derivedRestrictTensorToComplex a'' j'' M) ≫ (Functor.associator _ _ _).inv

/-- The morphism `derivedRestrictTensorComp₁₂ToComplex` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComp₁₂ToComplex :
    NatTrans.CommShift (derivedRestrictTensorComp₁₂ToComplex i₁ i₂ a'' j'' e Q M) ℤ := by
  dsimp only [derivedRestrictTensorComp₁₂ToComplex]
  infer_instance

/-- The diagram chase in the proof of `derivedRestrictTensorComp₁₂ToComplex_app`. -/
private lemma derivedRestrictTensorComp₁₂ToComplex_app_diagram {𝒞 𝒟 : Type*} [Category* 𝒞]
    [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {X Y Z : 𝒞} {W : 𝒟} (x : X ⟶ Y) (y y' : Y ⟶ Z)
    (z z' : F.obj Z ⟶ W) (hy : y = y') (hz : z = z') :
    𝟙 _ ≫ F.map (𝟙 _ ≫ x ≫ 𝟙 _ ≫ y ≫ 𝟙 _) ≫ 𝟙 _ ≫ z ≫ 𝟙 _ = F.map (x ≫ y') ≫ z' := by
  subst hy hz
  simp only [Category.id_comp, Category.comp_id]

/-- The morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to `(P ⊗_B Q) ⊗_C M` natural in `P` has the same
components as the morphism of functors of `P`, `Q` and `M`. -/
lemma derivedRestrictTensorComp₁₂ToComplex_app :
    (derivedRestrictTensorComp₁₂ToComplex i₁ i₂ a'' j'' e Q M).app P =
      (((derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e).app P).app Q).app M := by
  rw [derivedRestrictTensorComp₁₂Comparison_app_app_app]
  exact derivedRestrictTensorComp₁₂ToComplex_app_diagram
    ((derivedRestrictTensor a'' j'').flip.obj (DerivedCategory.Q.obj M)) _ _ _ _ _
    (derivedRestrictTensorToComplex_app e i₂ ((mapCochainComplex i₁).obj P) Q)
    (derivedRestrictTensorToComplex_app a'' j''
      (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q) M)

/-- For objects `X` of `D(C₂)` and `Y` of `D(C)`, the associativity isomorphism
`P ⊗ᴸ_B (X ⊗ᴸ_C Y) ≅ (P ⊗ᴸ_B X) ⊗ᴸ_C Y` as an isomorphism of functors of `P`. -/
def derivedRestrictTensorAssocIsoLeft (ha' : a'.Flat) (X : DerivedCategory (ModuleCat.{u} C₂))
    (Y : DerivedCategory (ModuleCat.{u} C)) :
    (derivedRestrictTensor a j).flip.obj (((derivedRestrictTensor a' j').obj X).obj Y) ≅
      ((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
          (derivedRestrictTensor e i₂).flip.obj X) ⋙ (derivedRestrictTensor a'' j'').flip.obj Y :=
  NatIso.ofComponents
    (fun P ↦ (((derivedRestrictTensorAssocIso hsq ha hj ha').app P).app X).app Y)
    fun f ↦ NatTrans.congr_app (NatTrans.congr_app
      ((derivedRestrictTensorAssocIso hsq ha hj ha').hom.naturality f) X) Y

/-- For `a'` flat, the associativity isomorphism `P ⊗ᴸ_B (X ⊗ᴸ_C Y) ≅ (P ⊗ᴸ_B X) ⊗ᴸ_C Y` as an
isomorphism of functors of `P` has the same components as the isomorphism of functors of `P`, `X`
and `Y`. -/
lemma derivedRestrictTensorAssocIsoLeft_hom_app (ha' : a'.Flat)
    (P : DerivedCategory (ModuleCat.{u} C₁)) (X : DerivedCategory (ModuleCat.{u} C₂))
    (Y : DerivedCategory (ModuleCat.{u} C)) :
    (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' X Y).hom.app P =
      (((derivedRestrictTensorAssocIso hsq ha hj ha').hom.app P).app X).app Y :=
  rfl

section KFlat

variable {Q M} (hQ : Q.KFlat) (hM : M.KFlat)

/-- For K-flat complexes `Q` and `M`, the canonical morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to
`(P ⊗_B Q) ⊗_C M` as an isomorphism of functors of the K-flat complex `P`. -/
def derivedRestrictTensorComp₁₂KFlatIso :
    (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).ι ⋙ DerivedCategory.Q ⋙
        ((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
          (derivedRestrictTensor e i₂).flip.obj (DerivedCategory.Q.obj Q)) ⋙
        (derivedRestrictTensor a'' j'').flip.obj (DerivedCategory.Q.obj M) ≅
      (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).ι ⋙
        ((mapCochainComplex i₁ ⋙ restrictTensorFunctor e i₂ Q) ⋙ restrictTensorFunctor a'' j'' M) ⋙
          DerivedCategory.Q :=
  haveI : ∀ P, IsIso ((Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).ι
      (derivedRestrictTensorComp₁₂ToComplex i₁ i₂ a'' j'' e Q M)).app P) := fun P ↦ by
    rw [Functor.whiskerLeft_app, derivedRestrictTensorComp₁₂ToComplex_app]
    exact isIso_derivedRestrictTensorComp₁₂Comparison P.property hQ hM
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft
    (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).ι
      (derivedRestrictTensorComp₁₂ToComplex i₁ i₂ a'' j'' e Q M))
  asIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).ι
    (derivedRestrictTensorComp₁₂ToComplex i₁ i₂ a'' j'' e Q M))

/-- The isomorphism `derivedRestrictTensorComp₁₂KFlatIso` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComp₁₂KFlatIsoHom :
    NatTrans.CommShift (derivedRestrictTensorComp₁₂KFlatIso (i₁ := i₁) (i₂ := i₂) (a'' := a'')
      (j'' := j'') (e := e) hQ hM).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft
    (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).ι
      (derivedRestrictTensorComp₁₂ToComplex i₁ i₂ a'' j'' e Q M)) ℤ)

/-- The inverse of `derivedRestrictTensorComp₁₂KFlatIso` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComp₁₂KFlatIsoInv :
    NatTrans.CommShift (derivedRestrictTensorComp₁₂KFlatIso (i₁ := i₁) (i₂ := i₂) (a'' := a'')
      (j'' := j'') (e := e) hQ hM).inv ℤ :=
  NatTrans.CommShift.of_iso_inv _ ℤ

/-- The associativity isomorphism for K-flat complexes `P`, `Q` and `M`, through the complexes. -/
def derivedRestrictTensorAssocLeftKFlat :
    KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₁)) ⋙
        (derivedRestrictTensor a j).flip.obj (((derivedRestrictTensor a' j').obj
          (DerivedCategory.Q.obj Q)).obj (DerivedCategory.Q.obj M)) ⟶
      KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₁)) ⋙
        ((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
          (derivedRestrictTensor e i₂).flip.obj (DerivedCategory.Q.obj Q)) ⋙
            (derivedRestrictTensor a'' j'').flip.obj (DerivedCategory.Q.obj M) :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (derivedRestrictTensorComp₂₃ToComplex a j a' j' Q M) ≫
    Functor.whiskerLeft _ (Functor.whiskerRight (restrictTensorAssocIsoLeft hsq ha hj Q M).hom
      DerivedCategory.Q) ≫
    (derivedRestrictTensorComp₁₂KFlatIso hQ hM).inv ≫ (Functor.associator _ _ _).inv

/-- The morphism `derivedRestrictTensorAssocLeftKFlat` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorAssocLeftKFlat :
    NatTrans.CommShift (derivedRestrictTensorAssocLeftKFlat hsq ha hj hQ hM) ℤ := by
  dsimp only [derivedRestrictTensorAssocLeftKFlat]
  infer_instance

/-- The diagram chase in the proof of `whiskerLeft_derivedRestrictTensorAssocIsoLeft_hom`. -/
private lemma whiskerLeft_derivedRestrictTensorAssocIsoLeft_hom_diagram {𝒟 : Type*} [Category* 𝒟]
    {X Y Z W : 𝒟} (θ : X ⟶ W) (α : X ⟶ Y) (φ : Y ⟶ Z) (β : W ≅ Z) (w : θ ≫ β.hom = α ≫ φ) :
    θ = 𝟙 _ ≫ α ≫ φ ≫ β.inv ≫ 𝟙 _ := by
  rw [Category.id_comp, Category.comp_id, ← reassoc_of% w, Iso.hom_inv_id, Category.comp_id]

/-- For K-flat complexes `Q` and `M` and `a'` flat, the restriction to K-flat complexes `P` of the
associativity isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` is the one computed through the
tensor products of complexes. -/
lemma whiskerLeft_derivedRestrictTensorAssocIsoLeft_hom (ha' : a'.Flat) :
    Functor.whiskerLeft (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₁)))
        (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' (DerivedCategory.Q.obj Q)
          (DerivedCategory.Q.obj M)).hom =
      derivedRestrictTensorAssocLeftKFlat hsq ha hj hQ hM := by
  refine NatTrans.ext (funext fun P ↦ ?_)
  have h := derivedRestrictTensorAssocIso_comparison hsq ha hj ha' P.obj Q M
  rw [← derivedRestrictTensorComp₁₂ToComplex_app, ← derivedRestrictTensorComp₂₃ToComplex_app] at h
  exact whiskerLeft_derivedRestrictTensorAssocIsoLeft_hom_diagram _ _ _
    ((derivedRestrictTensorComp₁₂KFlatIso hQ hM).app P) h

end KFlat

section General

variable {X X' : DerivedCategory (ModuleCat.{u} C₂)} {Y Y' : DerivedCategory (ModuleCat.{u} C)}
  (f : X ⟶ X') (g : Y ⟶ Y')

variable (a j a' j') in
/-- The morphism `P ⊗ᴸ_B (X ⊗ᴸ_C Y) ⟶ P ⊗ᴸ_B (X' ⊗ᴸ_C Y')` induced by morphisms `X ⟶ X'` and
`Y ⟶ Y'`, natural in `P`. -/
def derivedRestrictTensorComp₂₃Map :
    (derivedRestrictTensor a j).flip.obj (((derivedRestrictTensor a' j').obj X).obj Y) ⟶
      (derivedRestrictTensor a j).flip.obj (((derivedRestrictTensor a' j').obj X').obj Y') :=
  (derivedRestrictTensor a j).flip.map (((derivedRestrictTensor a' j').map f).app Y ≫
    ((derivedRestrictTensor a' j').obj X').map g)

/-- The morphism `derivedRestrictTensorComp₂₃Map` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComp₂₃Map :
    NatTrans.CommShift (derivedRestrictTensorComp₂₃Map a j a' j' f g) ℤ := by
  dsimp only [derivedRestrictTensorComp₂₃Map]
  infer_instance

/-- The diagram chase in the proof of `derivedRestrictTensorComp₂₃Map_inv_comp_hom`. -/
private lemma derivedRestrictTensorComp₂₃Map_diagram {𝒟₁ 𝒟₂ 𝒟 : Type*} [Category* 𝒟₁] [Category* 𝒟₂]
    [Category* 𝒟] (F : 𝒟₁ ⥤ 𝒟₂ ⥤ 𝒟) {X X' : 𝒟₁} {Y Y' : 𝒟₂} (f : X ≅ X') (g : Y ≅ Y') :
    ((F.map f.inv).app Y' ≫ (F.obj X).map g.inv) ≫ (F.map f.hom).app Y ≫ (F.obj X').map g.hom =
      𝟙 _ := by
  rw [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- For isomorphisms `f : X ≅ X'` and `g : Y ≅ Y'`, the endomorphism of `P ⊗ᴸ_B (X' ⊗ᴸ_C Y')`
induced by the inverses of `f` and `g` followed by `f` and `g` is the identity. -/
lemma derivedRestrictTensorComp₂₃Map_inv_comp_hom (f : X ≅ X') (g : Y ≅ Y') :
    derivedRestrictTensorComp₂₃Map a j a' j' f.inv g.inv ≫
      derivedRestrictTensorComp₂₃Map a j a' j' f.hom g.hom = 𝟙 _ :=
  ((derivedRestrictTensor a j).flip.map_comp _ _).symm.trans ((congrArg _
    (derivedRestrictTensorComp₂₃Map_diagram (derivedRestrictTensor a' j') f g)).trans
      ((derivedRestrictTensor a j).flip.map_id _))

variable (e i₁ i₂ a'' j'') in
/-- The morphism `(P ⊗ᴸ_B X) ⊗ᴸ_C Y ⟶ (P ⊗ᴸ_B X') ⊗ᴸ_C Y'` induced by morphisms `X ⟶ X'` and
`Y ⟶ Y'`, natural in `P`. -/
def derivedRestrictTensorComp₁₂Map :
    ((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
        (derivedRestrictTensor e i₂).flip.obj X) ⋙ (derivedRestrictTensor a'' j'').flip.obj Y ⟶
      ((totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙
        (derivedRestrictTensor e i₂).flip.obj X') ⋙ (derivedRestrictTensor a'' j'').flip.obj Y' :=
  Functor.whiskerRight (Functor.whiskerLeft _ ((derivedRestrictTensor e i₂).flip.map f)) _ ≫
    Functor.whiskerLeft _ ((derivedRestrictTensor a'' j'').flip.map g)

/-- The morphism `derivedRestrictTensorComp₁₂Map` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComp₁₂Map :
    NatTrans.CommShift (derivedRestrictTensorComp₁₂Map i₁ i₂ a'' j'' e f g) ℤ := by
  dsimp only [derivedRestrictTensorComp₁₂Map]
  infer_instance

/-- The diagram chase in the proof of `derivedRestrictTensorAssocIsoLeft_hom_naturality`. -/
private lemma derivedRestrictTensorAssocIsoLeft_hom_naturality_diagram {𝒟₁ 𝒟₂ 𝒟₃ 𝒟 : Type*}
    [Category* 𝒟₁] [Category* 𝒟₂] [Category* 𝒟₃] [Category* 𝒟] {F G : 𝒟₁ ⥤ 𝒟₂ ⥤ 𝒟₃ ⥤ 𝒟} (θ : F ⟶ G)
    (P : 𝒟₁) {X X' : 𝒟₂} {Y Y' : 𝒟₃} (f : X ⟶ X') (g : Y ⟶ Y') :
    (((F.obj P).map f).app Y ≫ ((F.obj P).obj X').map g) ≫ ((θ.app P).app X').app Y' =
      ((θ.app P).app X).app Y ≫ ((G.obj P).map f).app Y ≫ ((G.obj P).obj X').map g := by
  have h := NatTrans.congr_app ((θ.app P).naturality f) Y
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  rw [Category.assoc, ((θ.app P).app X').naturality g, reassoc_of% h]

/-- The associativity isomorphism is natural in `X` and `Y`, as an isomorphism of functors of
`P`. -/
lemma derivedRestrictTensorAssocIsoLeft_hom_naturality (ha' : a'.Flat) :
    derivedRestrictTensorComp₂₃Map a j a' j' f g ≫
        (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' X' Y').hom =
      (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' X Y).hom ≫
        derivedRestrictTensorComp₁₂Map i₁ i₂ a'' j'' e f g := by
  refine NatTrans.ext (funext fun P ↦ ?_)
  exact (congrArg (· ≫ _) (((derivedRestrictTensor a j).obj P).map_comp _ _)).trans
    (derivedRestrictTensorAssocIsoLeft_hom_naturality_diagram
      (derivedRestrictTensorAssocIso hsq ha hj ha').hom P f g)

/-- **Associativity and shifts.** The associativity isomorphism
`P ⊗ᴸ_B (X ⊗ᴸ_C Y) ≅ (P ⊗ᴸ_B X) ⊗ᴸ_C Y` commutes with the shifts of `P`. -/
instance instCommShiftDerivedRestrictTensorAssocIsoLeftHom (ha' : a'.Flat) :
    NatTrans.CommShift (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' X Y).hom ℤ := by
  have h₂ := Localization.essSurj
    (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₂)))
    (kFlatComplexQuasiIso _)
  have h₃ := Localization.essSurj (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C)))
    (kFlatComplexQuasiIso _)
  obtain ⟨Q, ⟨f⟩⟩ := h₂.mem_essImage X
  obtain ⟨M, ⟨g⟩⟩ := h₃.mem_essImage Y
  have h₀ : NatTrans.CommShift (derivedRestrictTensorAssocIsoLeft hsq ha hj ha'
      (DerivedCategory.Q.obj Q.obj) (DerivedCategory.Q.obj M.obj)).hom ℤ := by
    refine Localization.natTrans_commShift_of_whiskerLeft
      (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₁)))
      (kFlatComplexQuasiIso _) _ ?_
    rw [whiskerLeft_derivedRestrictTensorAssocIsoLeft_hom hsq ha hj Q.property M.property ha']
    exact instCommShiftDerivedRestrictTensorAssocLeftKFlat hsq ha hj Q.property M.property
  have h : (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' X Y).hom =
      derivedRestrictTensorComp₂₃Map a j a' j' f.inv g.inv ≫
        (derivedRestrictTensorAssocIsoLeft hsq ha hj ha' (DerivedCategory.Q.obj Q.obj)
          (DerivedCategory.Q.obj M.obj)).hom ≫
            derivedRestrictTensorComp₁₂Map i₁ i₂ a'' j'' e f.hom g.hom := by
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      (derivedRestrictTensorComp₂₃Map_inv_comp_hom (a := a) (j := j) (a' := a') (j' := j')
        f g).symm).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact derivedRestrictTensorAssocIsoLeft_hom_naturality hsq ha hj f.hom g.hom ha'
  rw [h]
  infer_instance

end General

end Assoc

end CochainComplex.ExtendScalars
