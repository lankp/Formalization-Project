/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ConnectingMorphismNatTrans.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Natural transformations that commute with the shift

Let `σ` be a natural transformation of functors that commute with the shift.

## Main results

* `DCAG.Triangulated.natTransCommShift_of_whiskerRight_eq`,
  `DCAG.Triangulated.natTransCommShift_of_whiskerLeft`,
  `DCAG.Triangulated.natTransCommShift_of_whiskerLeft_eq`: `σ` commutes with the shift if its
  composite with a faithful functor does, or with a functor that is surjective on objects.
* `DCAG.Triangulated.natTransCommShift_lift`, `DCAG.Triangulated.natTransCommShift_liftComp`: the
  case of functors to a full subcategory.
* `DCAG.Triangulated.natTransCommShift_rightDerivedDesc`: the natural transformation of a right
  derived functor given by one of the functor commutes with the shift if the given one does.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated

namespace DCAG.Triangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Two criteria -/

section Criteria

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A]

/-- Let `Θ` be a functor that commutes with the shift and is surjective on objects. If the composite
of `Θ` with `σ` commutes with the shift, then so does `σ`. -/
theorem natTransCommShift_of_whiskerLeft {X : Type*} [Category* X] [HasShift X A]
    (Θ : X ⥤ C) [Θ.CommShift A] (hΘ : ∀ Y : C, ∃ K : X, Θ.obj K = Y)
    {F₁ F₂ : C ⥤ D} [F₁.CommShift A] [F₂.CommShift A] (σ : F₁ ⟶ F₂)
    (h : NatTrans.CommShift (Functor.whiskerLeft Θ σ) A) : NatTrans.CommShift σ A := by
  have := h
  refine ⟨fun a ↦ ?_⟩
  ext Y
  obtain ⟨K, rfl⟩ := hΘ Y
  dsimp
  have key := NatTrans.shift_app_comm (Functor.whiskerLeft Θ σ) a K
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app,
    Category.assoc] at key
  rwa [← cancel_epi (F₁.map ((Θ.commShiftIso a).hom.app K)),
    reassoc_of% (σ.naturality ((Θ.commShiftIso a).hom.app K))]

/-- Let `Θ` be a faithful functor that commutes with the shift. If the composite of `σ` with `Θ` is,
up to isomorphisms that commute with the shift, a natural transformation that commutes with the
shift, then `σ` commutes with the shift. -/
theorem natTransCommShift_of_whiskerRight_eq (Θ : D ⥤ E) [Θ.CommShift A] [Θ.Faithful]
    {F₁ F₂ : C ⥤ D} [F₁.CommShift A] [F₂.CommShift A] (σ : F₁ ⟶ F₂)
    {G₁ G₂ : C ⥤ E} [G₁.CommShift A] [G₂.CommShift A]
    (u₁ : F₁ ⋙ Θ ≅ G₁) (u₂ : F₂ ⋙ Θ ≅ G₂) (σ₀ : G₁ ⟶ G₂)
    (hu₁ : NatTrans.CommShift u₁.hom A) (hu₂ : NatTrans.CommShift u₂.hom A)
    (hσ₀ : NatTrans.CommShift σ₀ A)
    (h : Functor.whiskerRight σ Θ = u₁.hom ≫ σ₀ ≫ u₂.inv) :
    NatTrans.CommShift σ A := by
  have := hu₁
  have := hu₂
  have := hσ₀
  refine NatTrans.CommShift.of_comp_faithful (G := Θ) ?_
  rw [h]
  infer_instance

/-- Let `Θ` be a functor that commutes with the shift and is surjective on objects. If the composite
of `Θ` with `σ` is, up to isomorphisms that commute with the shift, a natural transformation that
commutes with the shift, then `σ` commutes with the shift. -/
theorem natTransCommShift_of_whiskerLeft_eq {X : Type*} [Category* X] [HasShift X A]
    (Θ : X ⥤ C) [Θ.CommShift A] (hΘ : ∀ Y : C, ∃ K : X, Θ.obj K = Y)
    {F₁ F₂ : C ⥤ D} [F₁.CommShift A] [F₂.CommShift A] (σ : F₁ ⟶ F₂)
    {G₁ G₂ : X ⥤ D} [G₁.CommShift A] [G₂.CommShift A]
    (u₁ : Θ ⋙ F₁ ≅ G₁) (u₂ : Θ ⋙ F₂ ≅ G₂) (σ₀ : G₁ ⟶ G₂)
    (hu₁ : NatTrans.CommShift u₁.hom A) (hu₂ : NatTrans.CommShift u₂.hom A)
    (hσ₀ : NatTrans.CommShift σ₀ A)
    (h : Functor.whiskerLeft Θ σ = u₁.hom ≫ σ₀ ≫ u₂.inv) :
    NatTrans.CommShift σ A := by
  have := hu₁
  have := hu₂
  have := hσ₀
  refine natTransCommShift_of_whiskerLeft A Θ hΘ σ ?_
  rw [h]
  infer_instance

end Criteria

/-! ### Natural transformations between functors into a full subcategory -/

section Lift

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  (P : ObjectProperty D) (Q : ObjectProperty E)
  (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A]
  [P.IsStableUnderShift A] [Q.IsStableUnderShift A]

/-- A natural transformation of two functors to a full subcategory commutes with the shift if it
does as one of functors to the ambient category. -/
theorem natTransCommShift_lift {F₁ F₂ : C ⥤ D} [F₁.CommShift A] [F₂.CommShift A]
    (hF₁ : ∀ X, P (F₁.obj X)) (hF₂ : ∀ X, P (F₂.obj X)) (σ₀ : F₁ ⟶ F₂)
    (hσ₀ : NatTrans.CommShift σ₀ A) (σ : P.lift F₁ hF₁ ⟶ P.lift F₂ hF₂)
    (hσ : ∀ X, (σ.app X).hom = σ₀.app X) :
    NatTrans.CommShift σ A := by
  refine natTransCommShift_of_whiskerRight_eq A P.ι σ
    (P.liftCompιIso F₁ hF₁) (P.liftCompιIso F₂ hF₂) σ₀ inferInstance inferInstance hσ₀ ?_
  ext X
  simp [ObjectProperty.liftCompιIso, hσ X]

/-- A natural transformation from the composite of two functors to full subcategories to a third one
commutes with the shift if it does as one of functors to the ambient category. -/
theorem natTransCommShift_liftComp {Φ : C ⥤ D} {Ψ : D ⥤ E} {Λ : C ⥤ E}
    [Φ.CommShift A] [Ψ.CommShift A] [Λ.CommShift A]
    (hΦ : ∀ X, P (Φ.obj X)) (hΨ : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ Ψ).obj X))
    (hΛ : ∀ X, Q (Λ.obj X)) (ρ : Φ ⋙ Ψ ⟶ Λ) (hρ : NatTrans.CommShift ρ A)
    (σ : P.lift Φ hΦ ⋙ Q.lift (P.ι ⋙ Ψ) hΨ ⟶ Q.lift Λ hΛ)
    (hσ : ∀ X, (σ.app X).hom = ρ.app X) :
    NatTrans.CommShift σ A := by
  refine natTransCommShift_of_whiskerRight_eq A Q.ι σ
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (P.lift Φ hΦ)
        (Q.liftCompιIso (P.ι ⋙ Ψ) hΨ) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (P.liftCompιIso Φ hΦ) Ψ)
    (Q.liftCompιIso Λ hΛ) ρ ?_ inferInstance hρ ?_
  · dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom]
    infer_instance
  · ext X
    simp [ObjectProperty.liftCompιIso, hσ X]

end Lift

/-! ### Descent along a right derived functor -/

section Descent

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {L : C ⥤ D} {F : C ⥤ E} (RF : D ⥤ E) (α : F ⟶ L ⋙ RF)
  (W : MorphismProperty C) [L.IsLocalization W] [RF.IsRightDerivedFunctor α W]
  (A : Type*) [AddGroup A] [HasShift C A] [HasShift D A] [HasShift E A]
  [W.IsCompatibleWithShift A] [F.CommShift A] [L.CommShift A] [RF.CommShift A]
  [NatTrans.CommShift α A]
  (G : D ⥤ E) [G.CommShift A] (β : F ⟶ L ⋙ G) [NatTrans.CommShift β A]

/-- Let `RF` be a right derived functor of `F` along `L`, with a unit that commutes with the shift.
If `β : F ⟶ L ⋙ G` commutes with the shift, then so does the natural transformation `RF ⟶ G` it
gives. -/
theorem natTransCommShift_rightDerivedDesc :
    NatTrans.CommShift (RF.rightDerivedDesc α W G β) A where
  shift_comm a := by
    refine Functor.rightDerived_ext (CategoryTheory.shiftFunctor D a ⋙ RF)
      (Functor.IsRightDerivedFunctor.precomposeShiftNatTrans RF α a) W
      (G ⋙ CategoryTheory.shiftFunctor E a) _ _ ?_
    ext X
    dsimp
    have hα := NatTrans.shift_app_comm α a X
    have hβ := NatTrans.shift_app_comm β a X
    simp only [Functor.commShiftIso_comp_hom_app] at hα hβ
    have hnat : RF.map ((Functor.commShiftIso L a).hom.app X) ≫
        (RF.rightDerivedDesc α W G β).app ((CategoryTheory.shiftFunctor D a).obj (L.obj X)) =
        (RF.rightDerivedDesc α W G β).app (L.obj ((CategoryTheory.shiftFunctor C a).obj X)) ≫
          G.map ((Functor.commShiftIso L a).hom.app X) :=
      (RF.rightDerivedDesc α W G β).naturality _
    simp only [Functor.IsRightDerivedFunctor.precomposeShiftNatTrans_app, Category.assoc]
    rw [reassoc_of% hnat, Functor.rightDerived_fac_app_assoc RF α W G β,
      ← reassoc_of% hα, ← (CategoryTheory.shiftFunctor E a).map_comp,
      Functor.rightDerived_fac_app RF α W G β, hβ]

end Descent

end DCAG.Triangulated

end
