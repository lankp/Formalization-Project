/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/RightDerivedOfAnIsomorphicFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Right derived functors of isomorphic functors

## Main definitions

* `DCAG.DerivedFunctorTransport.mapHomotopyCategoryIso`: an isomorphism of additive functors induces
  one of the functors on homotopy categories.

## Main results

* `DCAG.DerivedFunctorTransport.isLeftKanExtension_of_natIso`: a left Kan extension of `F` is one of
  every functor isomorphic to `F`.
* `DCAG.DerivedFunctorTransport.isRightDerivedFunctor_of_natIso`: a right derived functor of `F` is
  one of every functor isomorphic to `F`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctorTransport

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {H : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]
  {L : C ⥤ D} {F F₀ : C ⥤ H} {RF : D ⥤ H}

/-- A left Kan extension of `F` along `L` is one of every functor isomorphic to `F`. -/
theorem isLeftKanExtension_of_natIso (e : F ≅ F₀) (α : F ⟶ L ⋙ RF)
    [RF.IsLeftKanExtension α] : RF.IsLeftKanExtension (e.inv ≫ α) := by
  obtain ⟨hu⟩ := (inferInstance : RF.IsLeftKanExtension α).nonempty_isUniversal
  refine ⟨⟨IsInitial.ofUniqueHom (fun G ↦ StructuredArrow.homMk
    (hu.to (StructuredArrow.mk (e.hom ≫ G.hom))).right ?_) ?_⟩⟩
  · have h := (hu.to (StructuredArrow.mk (e.hom ≫ G.hom))).w
    dsimp at h ⊢
    rw [Category.assoc, h, Iso.inv_hom_id_assoc]
  · intro G m
    refine StructuredArrow.hom_ext _ _ (hu.hom_ext ?_)
    have hm := m.w
    have h := (hu.to (StructuredArrow.mk (e.hom ≫ G.hom))).w
    dsimp at hm h ⊢
    rw [h, ← hm, Category.assoc, Iso.hom_inv_id_assoc]

variable (W : MorphismProperty C) [L.IsLocalization W]

/-- A right derived functor of `F` is one of every functor isomorphic to `F`. -/
theorem isRightDerivedFunctor_of_natIso (e : F ≅ F₀) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] : RF.IsRightDerivedFunctor (e.inv ≫ α) W :=
  have := (inferInstance : RF.IsRightDerivedFunctor α W).isLeftKanExtension
  ⟨isLeftKanExtension_of_natIso e α⟩

/-- An isomorphism of additive functors induces an isomorphism of the functors on homotopy
categories. -/
def mapHomotopyCategoryIso {ι : Type*} {V : Type*} [Category V] [Preadditive V]
    {V' : Type*} [Category V'] [Preadditive V'] {G G' : V ⥤ V'} [G.Additive] [G'.Additive]
    (e : G ≅ G') (c : ComplexShape ι) :
    G.mapHomotopyCategory c ≅ G'.mapHomotopyCategory c where
  hom := NatTrans.mapHomotopyCategory e.hom c
  inv := NatTrans.mapHomotopyCategory e.inv c
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id, NatTrans.mapHomotopyCategory_id]

end DCAG.DerivedFunctorTransport

end
