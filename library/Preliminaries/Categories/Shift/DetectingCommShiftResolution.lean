/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/DetectingCommShiftResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.Categories.Shift.DetectingCommShiftTwo

/-!
# Detecting the commutation with the shift on resolutions

Let `η : F ⟶ G` be a transformation of functors that commute with the shift. If every object `X`
receives a morphism `p : P ⟶ X` from a class of objects with `F.map p` invertible, then `η` commutes
with the shift if it does on that class. The same holds for bifunctors, in each variable. An example
is the class of K-flat complexes. -/

@[expose] public section

universe v u v' u' v'' u''

namespace CategoryTheory.NatTrans

open Category _root_.CategoryTheory.Functor

section OneVariable

variable {V : Type u} [Category.{v} V] {H : Type u'} [Category.{v'} H]
  {E : Type u''} [Category.{v''} E] {M : Type*} [AddMonoid M]
  [HasShift V M] [HasShift H M] [HasShift E M]

/-- If the restriction of `η` along `q` commutes with the shift, `η` commutes with the shift at the
objects of the image of `q`. -/
theorem shift_app_comm_of_whiskerLeft (q : V ⥤ H) [q.CommShift M]
    {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] (η : F ⟶ G)
    (h : NatTrans.CommShift (Functor.whiskerLeft q η) M) (a : M) (P : V) :
    (F.commShiftIso a).hom.app (q.obj P) ≫ (shiftFunctor E a).map (η.app (q.obj P)) =
      η.app ((shiftFunctor H a).obj (q.obj P)) ≫ (G.commShiftIso a).hom.app (q.obj P) := by
  have hc := NatTrans.shift_app_comm (Functor.whiskerLeft q η) a P
  have hn := η.naturality ((q.commShiftIso a).hom.app P)
  dsimp at hc hn ⊢
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hc
  rw [← cancel_epi (F.map ((q.commShiftIso a).hom.app P)), ← Category.assoc, hc,
    ← Category.assoc, ← hn, Category.assoc]

/-- If a functor that commutes with the shift inverts a morphism, it inverts its shifts. -/
theorem isIso_map_shiftFunctor_map {F : H ⥤ E} [F.CommShift M] {X Y : H} (p : X ⟶ Y)
    [IsIso (F.map p)] (a : M) : IsIso (F.map ((shiftFunctor H a).map p)) := by
  have h : F.map ((shiftFunctor H a).map p) =
      (F.commShiftIso a).hom.app X ≫ (shiftFunctor E a).map (F.map p) ≫
        (F.commShiftIso a).inv.app Y := by
    rw [← Category.assoc, ← F.commShiftIso_hom_naturality p a, Category.assoc,
      Iso.hom_inv_id_app]
    simp
  rw [h]
  infer_instance

/-- Let `p : P ⟶ X` be a morphism such that `F` inverts `p⟦a⟧`. If `η` commutes with the shift by
`a` at `P`, it does at `X`. -/
theorem shift_app_comm_of_isIso_map {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] (η : F ⟶ G)
    (a : M) {P X : H} (p : P ⟶ X) [IsIso (F.map ((shiftFunctor H a).map p))]
    (hP : (F.commShiftIso a).hom.app P ≫ (shiftFunctor E a).map (η.app P) =
      η.app ((shiftFunctor H a).obj P) ≫ (G.commShiftIso a).hom.app P) :
    (F.commShiftIso a).hom.app X ≫ (shiftFunctor E a).map (η.app X) =
      η.app ((shiftFunctor H a).obj X) ≫ (G.commShiftIso a).hom.app X := by
  have h₁ := F.commShiftIso_hom_naturality p a
  have h₂ := G.commShiftIso_hom_naturality p a
  have h₃ := η.naturality p
  have h₄ := η.naturality ((shiftFunctor H a).map p)
  dsimp at h₁ h₂ h₃ h₄ ⊢
  rw [← cancel_epi (F.map ((shiftFunctor H a).map p)), ← Category.assoc, h₁, Category.assoc,
    ← Functor.map_comp, h₃, Functor.map_comp, ← Category.assoc, hP, Category.assoc, ← h₂,
    ← Category.assoc, ← h₄, Category.assoc]

/-- Let every object `X` receive, for every `a`, a morphism `p : q.obj P ⟶ X` such that `F` inverts
`p⟦a⟧`. If the restriction of `η` along `q` commutes with the shift, so does `η`. -/
theorem commShift_of_whiskerLeft_of_resolution (q : V ⥤ H) [q.CommShift M]
    {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] (η : F ⟶ G)
    (hres : ∀ (a : M) (X : H), ∃ (P : V) (p : q.obj P ⟶ X),
      IsIso (F.map ((shiftFunctor H a).map p)))
    (h : NatTrans.CommShift (Functor.whiskerLeft q η) M) :
    NatTrans.CommShift η M := by
  apply NatTrans.CommShift.of_core
  intro a
  constructor
  refine NatTrans.ext (funext fun X ↦ ?_)
  obtain ⟨P, p, _⟩ := hres a X
  have := shift_app_comm_of_isIso_map η a p (shift_app_comm_of_whiskerLeft q η h a P)
  dsimp at this ⊢
  exact this

end OneVariable

section TwoVariables

variable {C₁ : Type u} {C₂ : Type u'} {D : Type u''}
  [Category.{v} C₁] [Category.{v'} C₂] [Category.{v''} D]
  {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]
  {G₁ G₂ : C₁ ⥤ C₂ ⥤ D} (τ : G₁ ⟶ G₂) (h : CommShift₂Setup D M)
  [G₁.CommShift₂ h] [G₂.CommShift₂ h]

namespace CommShift₂

/-- Shift-compatibility transfers along a naturality square whose two parallel sides are
shift-compatible and the first of them invertible. -/
private theorem commShift_of_naturality_square {C' : Type*} [Category C'] [HasShift C' M]
    {A B A' B' : C' ⥤ D} (α : A ⟶ B) (β : A' ⟶ B') (σ : A ⟶ A') (σ' : B ⟶ B') [IsIso α]
    [A.CommShift M] [B.CommShift M] [A'.CommShift M] [B'.CommShift M]
    [NatTrans.CommShift α M] [NatTrans.CommShift β M] (hσ : NatTrans.CommShift σ M)
    (hn : α ≫ σ' = σ ≫ β) : NatTrans.CommShift σ' M := by
  have : NatTrans.CommShift (inv α) M := NatTrans.CommShift.of_isIso _ M
  exact commShift_of_eq (θ := inv α ≫ σ ≫ β) (by rw [← hn, IsIso.inv_hom_id_assoc])

/-- Let `p : P ⟶ X₁` be a morphism with `G₁.map p` invertible. If `τ.app P` commutes with the shift,
so does `τ.app X₁`. -/
theorem commShift_app_of_isIso_map {P X₁ : C₁} (p : P ⟶ X₁) [IsIso (G₁.map p)]
    (hτ : NatTrans.CommShift (τ.app P) M) : NatTrans.CommShift (τ.app X₁) M := by
  have : NatTrans.CommShift (G₁.map p) M :=
    Functor.CommShift₂.commShift_map (G := G₁) (h := h) p
  have : NatTrans.CommShift (G₂.map p) M :=
    Functor.CommShift₂.commShift_map (G := G₂) (h := h) p
  exact commShift_of_naturality_square (G₁.map p) (G₂.map p) _ _ hτ (τ.naturality p)

/-- Let `p : P ⟶ X₂` be a morphism with `G₁.flip.map p` invertible. If `τ.flipApp P` commutes with
the shift, so does `τ.flipApp X₂`. -/
theorem commShift_flipApp_of_isIso_map {P X₂ : C₂} (p : P ⟶ X₂) [IsIso (G₁.flip.map p)]
    (hτ : NatTrans.CommShift (τ.flipApp P) M) : NatTrans.CommShift (τ.flipApp X₂) M := by
  have : NatTrans.CommShift (G₁.flip.map p) M :=
    Functor.CommShift₂.commShift_flip_map (G := G₁) (h := h) p
  have : NatTrans.CommShift (G₂.flip.map p) M :=
    Functor.CommShift₂.commShift_flip_map (G := G₂) (h := h) p
  exact commShift_of_naturality_square (G₁.flip.map p) (G₂.flip.map p) _ _ hτ
    (((flipFunctor C₁ C₂ D).map τ).naturality p)

end CommShift₂

end TwoVariables

end CategoryTheory.NatTrans

end
