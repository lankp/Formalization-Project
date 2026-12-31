/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryComparisons.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Functors on derived categories induced by exact functors, and natural transformations

## Main definitions

* `DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso`: isomorphic exact functors induce
  isomorphic functors on derived categories.
* `DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso`: a composition of exact functors
  induces the composition of the functors.

## Main results

* `DCAG.DerivedCategoryComparisons.localization_liftNatTrans_commShift`: a natural transformation
  induced on a localization commutes with the shift if the original one does.
* `DCAG.DerivedCategoryComparisons.isIso_app_isTriangulated`: the objects at which a natural
  transformation of triangulated functors is invertible form a triangulated subcategory.
* `DCAG.DerivedCategoryComparisons.isIso_app_of_retract`,
  `DCAG.DerivedCategoryComparisons.isIso_app_colimit_of_preserves`: they are closed under retracts
  and under the colimits that both functors preserve.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open ZeroObject

universe w₃ w₂ w₁

namespace DCAG.DerivedCategoryComparisons

section Descent

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- Isomorphic exact functors induce isomorphic functors on derived categories. -/
def mapDerivedCategoryIsoOfNatIso (F G : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
      DerivedCategory.Q)

/-- The composition of the functors that `F` and `G` induce on derived categories is given by
applying `F ⋙ G` to complexes. -/
def mapDerivedCategoryCompLiftingIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅
      (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
      DerivedCategory.Q

/-- The composition of the functors that `F` and `G` induce on derived categories lifts the functor
that `F ⋙ G` induces on complexes. -/
instance liftingMapDerivedCategoryComp (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    Localization.Lifting (DerivedCategory.Q)
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
  ⟨mapDerivedCategoryCompLiftingIso F G⟩

/-- The isomorphism `mapDerivedCategoryCompLiftingIso` commutes with the shift. -/
instance commShift_mapDerivedCategoryCompLiftingIso_hom (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    NatTrans.CommShift (mapDerivedCategoryCompLiftingIso F G).hom ℤ := by
  have : NatTrans.CommShift
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.up ℤ)).hom ℤ := by
    refine NatTrans.CommShift.of_core fun n ↦ ⟨?_⟩
    ext K i
    simp [Functor.commShiftIso_comp_hom_app]
  unfold mapDerivedCategoryCompLiftingIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] in
/-- The isomorphism between the functor that `F ⋙ G` induces on complexes and the composition of
those of `F` and `G` is the identity at each complex. -/
lemma mapHomologicalComplexCompIso_refl_hom_app (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [G.Additive] (P : CochainComplex C₁ ℤ) :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
      (ComplexShape.up ℤ)).hom.app P = 𝟙 _ := by
  ext i
  simp

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] in
/-- The inverse of the isomorphism between the functor that `F ⋙ G` induces on complexes and the
composition of those of `F` and `G` is the identity at each complex. -/
@[simp]
lemma mapHomologicalComplexCompIso_refl_inv_app (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [G.Additive] (P : CochainComplex C₁ ℤ) :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
      (ComplexShape.up ℤ)).inv.app P = 𝟙 _ := by
  ext i
  simp

/-- The functor on derived categories induced by a composition `F ⋙ G` of exact functors is the
composition of those induced by `F` and `G`. -/
def mapDerivedCategoryCompIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (Iso.refl _)

/-- The value of `mapDerivedCategoryIsoOfNatIso` at a complex. -/
lemma mapDerivedCategoryIsoOfNatIso_hom_app_Q (F G : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G)
    (P : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryIsoOfNatIso F G e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  simp [mapDerivedCategoryIsoOfNatIso]
  all_goals rfl

/-- The value of the inverse of `mapDerivedCategoryCompIso` at a complex. -/
lemma mapDerivedCategoryCompIso_inv_app_Q (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (P : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryCompIso F G).inv.app (DerivedCategory.Q.obj P) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        (F ⋙ G).mapDerivedCategoryFactors.inv.app P := by
  simp [mapDerivedCategoryCompIso, Localization.Lifting.iso,
    mapDerivedCategoryCompLiftingIso, mapHomologicalComplexCompIso_refl_hom_app]

/-- For an exact functor `F` and a complex `K`, the identification of `D(F)(K)` with `F(K)` through
the homotopy category is the one through the category of complexes. -/
@[reassoc]
lemma mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom (F : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C₁ ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.quotientCompQhIso C₂).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C₁).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K := by
  have hd : DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
        (DerivedCategory.quotientCompQhIso C₂).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (DerivedCategory.quotientCompQhIso C₂).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    (congrArg (fun t ↦ t ≫ (DerivedCategory.quotientCompQhIso C₂).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      (DerivedCategory.Qh.map_id _)).trans (Category.id_comp _)
  have hcde : (DerivedCategory.quotientCompQhIso C₂).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
            ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
          (DerivedCategory.quotientCompQhIso C₂).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      𝟙 _ :=
    (congrArg (fun t ↦ (DerivedCategory.quotientCompQhIso C₂).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫ t) hd).trans
      (Iso.inv_hom_id_app _ _)
  refine (congrArg (fun t ↦ t ≫ (DerivedCategory.quotientCompQhIso C₂).hom.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (F.mapDerivedCategoryFactorsh_hom_app K)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (fun t ↦ F.mapDerivedCategory.map
      ((DerivedCategory.quotientCompQhIso C₁).hom.app K) ≫ t) ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun t ↦ F.mapDerivedCategoryFactors.hom.app K ≫ t)
    ((Category.assoc _ _ _).trans hcde)).trans (Category.comp_id _)

/-- The value of `mapDerivedCategoryCompIso` at a complex. -/
lemma mapDerivedCategoryCompIso_hom_app_Q (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (P : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj P) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app P ≫
        G.mapDerivedCategoryFactors.inv.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app P) := by
  rw [← cancel_mono ((mapDerivedCategoryCompIso F G).inv.app (DerivedCategory.Q.obj P)),
    Iso.hom_inv_id_app, mapDerivedCategoryCompIso_inv_app_Q]
  simp

end Descent

/-! ### The shift on a localization -/

/-- The isomorphism `F'(X⟦n⟧) ≅ F'(X)⟦n⟧` for a functor `F'` on a localization, in terms of that for
the functor `F` that it lifts. -/
private lemma commShiftIso_lifting_hom_app
    {A B E : Type*} [Category A] [Category B] [Category E]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift E ℤ]
    (L : A ⥤ B) (W : MorphismProperty A) [L.IsLocalization W]
    (F : A ⥤ E) (F' : B ⥤ E) [Localization.Lifting L W F F']
    [L.CommShift ℤ] [F.CommShift ℤ] [F'.CommShift ℤ]
    [NatTrans.CommShift (Localization.Lifting.iso L W F F').hom ℤ] (n : ℤ) (X : A) :
    (F'.commShiftIso n).hom.app (L.obj X) =
      F'.map ((L.commShiftIso n).inv.app X) ≫
        (Localization.Lifting.iso L W F F').hom.app (X⟦n⟧) ≫
        (F.commShiftIso n).hom.app X ≫
        (shiftFunctor E n).map ((Localization.Lifting.iso L W F F').inv.app X) := by
  have hF := NatTrans.shift_app_comm (Localization.Lifting.iso L W F F').hom n X
  simp only [Functor.commShiftIso_comp_hom_app] at hF
  apply (cancel_mono ((shiftFunctor E n).map
    ((Localization.Lifting.iso L W F F').hom.app X))).1
  calc
    (F'.commShiftIso n).hom.app (L.obj X) ≫
        (shiftFunctor E n).map ((Localization.Lifting.iso L W F F').hom.app X) =
      F'.map ((L.commShiftIso n).inv.app X) ≫
        (F'.map ((L.commShiftIso n).hom.app X) ≫
          (F'.commShiftIso n).hom.app (L.obj X) ≫
          (shiftFunctor E n).map ((Localization.Lifting.iso L W F F').hom.app X)) := by simp
    _ = F'.map ((L.commShiftIso n).inv.app X) ≫
        ((Localization.Lifting.iso L W F F').hom.app (X⟦n⟧) ≫
          (F.commShiftIso n).hom.app X) := by
      simpa [Category.assoc] using congrArg
        (fun f ↦ F'.map ((L.commShiftIso n).inv.app X) ≫ f) hF
    _ = (F'.map ((L.commShiftIso n).inv.app X) ≫
        (Localization.Lifting.iso L W F F').hom.app (X⟦n⟧) ≫
        (F.commShiftIso n).hom.app X ≫
        (shiftFunctor E n).map ((Localization.Lifting.iso L W F F').inv.app X)) ≫
        (shiftFunctor E n).map ((Localization.Lifting.iso L W F F').hom.app X) := by
          simp [Category.assoc]

/-- A natural transformation induced on a localization commutes with the shift if the original one
does, and the two isomorphisms of the lifts do. -/
lemma localization_liftNatTrans_commShift
    {A B E : Type*} [Category A] [Category B] [Category E]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift E ℤ]
    (L : A ⥤ B) (W : MorphismProperty A) [L.IsLocalization W]
    (F G : A ⥤ E) (F' G' : B ⥤ E)
    [Localization.Lifting L W F F'] [Localization.Lifting L W G G']
    (τ : F ⟶ G) [L.CommShift ℤ] [F.CommShift ℤ] [G.CommShift ℤ]
    [F'.CommShift ℤ] [G'.CommShift ℤ] [NatTrans.CommShift τ ℤ]
    [NatTrans.CommShift (Localization.Lifting.iso L W F F').hom ℤ]
    [NatTrans.CommShift (Localization.Lifting.iso L W G G').hom ℤ] :
    NatTrans.CommShift (Localization.liftNatTrans L W F G F' G' τ) ℤ := by
  apply NatTrans.CommShift.of_core
  intro n
  constructor
  apply Localization.natTrans_ext L W
  intro X
  let β := Localization.liftNatTrans L W F G F' G' τ
  change (F'.commShiftIso n).hom.app (L.obj X) ≫
      ((β.app (L.obj X))⟦n⟧') =
    β.app ((L.obj X)⟦n⟧) ≫ (G'.commShiftIso n).hom.app (L.obj X)
  rw [commShiftIso_lifting_hom_app L W F F', commShiftIso_lifting_hom_app L W G G']
  have hβ' : β.app ((L.obj X)⟦n⟧) ≫
      G'.map ((L.commShiftIso n).inv.app X) =
    F'.map ((L.commShiftIso n).inv.app X) ≫ β.app (L.obj (X⟦n⟧)) := by
    simp [Functor.comp_obj]
  rw [reassoc_of% hβ']
  simp [β, Localization.liftNatTrans_app, Functor.map_comp, Category.assoc]
  simp only [← Category.assoc]
  simpa [Category.assoc, Functor.commShiftIso_comp_hom_app] using congrArg
    (fun g ↦ F'.map ((L.commShiftIso n).inv.app X) ≫
      (Localization.Lifting.iso L W F F').hom.app (X⟦n⟧) ≫ g ≫
      (shiftFunctor E n).map ((Localization.Lifting.iso L W G G').inv.app X))
    (NatTrans.shift_app_comm τ n X)

/-! ### The objects at which a natural transformation is invertible -/

/-- If a natural transformation is invertible at `Y`, then it is invertible at every retract of `Y`.
-/
lemma isIso_app_of_retract {A B : Type*} [Category A] [Category B]
    {F G : A ⥤ B} (η : F ⟶ G) {X Y : A} (rt : Retract X Y)
    (hY : IsIso (η.app Y)) : IsIso (η.app X) := by
  refine ⟨⟨G.map rt.i ≫ inv (η.app Y) ≫ F.map rt.r, ?_, ?_⟩⟩
  · rw [← η.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, rt.retract, F.map_id]
  · rw [Category.assoc, Category.assoc, η.naturality rt.r, IsIso.inv_hom_id_assoc,
      ← G.map_comp, rt.retract, G.map_id]

/-- The objects at which a natural transformation is invertible are closed under isomorphisms. -/
lemma isIso_app_isClosedUnderIsomorphisms
    {A E : Type*} [Category A] [Category E]
    {F G : A ⥤ E} (η : F ⟶ G) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X ↦ IsIso (η.app X)) where
  of_iso e hX := (NatTrans.isIso_app_iff_of_iso η e).1 hX

/-- The objects at which a natural transformation of triangulated functors that commutes with the
shift is invertible form a triangulated subcategory. -/
lemma isIso_app_isTriangulated
    {A E : Type*} [Category A] [Category E]
    [HasZeroObject A] [HasZeroObject E] [Preadditive A] [Preadditive E]
    [HasShift A ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated A] [Pretriangulated E]
    (F G : A ⥤ E) [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ] :
    ObjectProperty.IsTriangulated (fun X ↦ IsIso (η.app X)) := by
  refine {
    exists_zero := ?_
    isStableUnderShiftBy := fun n ↦ ⟨?_⟩
    ext₂' := ?_ }
  · exact ⟨0, isZero_zero A, isIso_of_source_target_iso_zero _
      (F.map_isZero (isZero_zero A)).isoZero (G.map_isZero (isZero_zero A)).isoZero⟩
  · intro X (hX : IsIso (η.app X))
    have : IsIso (η.app (X⟦n⟧) ≫ (G.commShiftIso n).hom.app X) := by
      rw [← NatTrans.shift_app_comm η n X]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((G.commShiftIso n).hom.app X)
  · intro T hT h₁ h₃
    let φ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
      Pretriangulated.Triangle.homMk _ _ (η.app T.obj₁) (η.app T.obj₂) (η.app T.obj₃)
        (η.naturality T.mor₁) (η.naturality T.mor₂) (by
          dsimp [Functor.mapTriangle]
          rw [Category.assoc, NatTrans.shift_app_comm η (1 : ℤ) T.obj₁,
            η.naturality_assoc])
    exact ⟨T.obj₂, Pretriangulated.isIso₂_of_isIso₁₃ φ (F.map_distinguished T hT)
      (G.map_distinguished T hT) h₁ h₃, ⟨Iso.refl _⟩⟩

/-- Let `c` be a cocone that `F` and `G` carry to colimits. A natural transformation `F ⟶ G` that is
invertible at the objects of the diagram is invertible at the point of `c`. -/
lemma isIso_app_of_isColimit
    {J A E : Type*} [Category J] [Category A] [Category E]
    (F G : A ⥤ E) (η : F ⟶ G) {K : J ⥤ A} {c : Cocone K}
    (hF : IsColimit (F.mapCocone c)) (hG : IsColimit (G.mapCocone c))
    (h : ∀ j, IsIso (η.app (K.obj j))) : IsIso (η.app c.pt) := by
  have hα : IsIso (Functor.whiskerLeft K η) :=
    (NatTrans.isIso_iff_isIso_app _).2 h
  have heq : η.app c.pt =
      (IsColimit.coconePointsIsoOfNatIso hF hG (asIso (Functor.whiskerLeft K η))).hom := by
    refine hF.hom_ext fun j ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact η.naturality (c.ι.app j)
  rw [heq]
  infer_instance

/-- Let `F` and `G` preserve the colimit of `K`. A natural transformation `F ⟶ G` that is invertible
at the objects of `K` is invertible at the colimit. -/
lemma isIso_app_colimit_of_preserves
    {J A E : Type*} [Category J] [Category A] [Category E]
    (F G : A ⥤ E) (η : F ⟶ G) (K : J ⥤ A) [HasColimit K]
    [PreservesColimit K F] [PreservesColimit K G]
    (h : ∀ j, IsIso (η.app (K.obj j))) : IsIso (η.app (colimit K)) :=
  isIso_app_of_isColimit F G η (isColimitOfPreserves F (colimit.isColimit K))
    (isColimitOfPreserves G (colimit.isColimit K)) h

section CompCommShift

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The isomorphism `mapDerivedCategoryCompIso` commutes with the shift. -/
instance commShift_mapDerivedCategoryCompIso_hom (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    NatTrans.CommShift (mapDerivedCategoryCompIso F G).hom ℤ :=
  letI : NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F ⋙ G).mapDerivedCategory).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (F ⋙ G).mapDerivedCategoryFactors.hom ℤ)
  letI : NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory)).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (mapDerivedCategoryCompLiftingIso F G).hom ℤ)
  localization_liftNatTrans_commShift DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (𝟙 _)

end CompCommShift

end DCAG.DerivedCategoryComparisons
