/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteCoproductSpace.lean and
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Products and Cartesian squares of presheaves and sheaves of sets

## Main results

* `CategoryTheory.IsPullback.of_forall_yoneda`: a square of presheaves is Cartesian if
  representable presheaves see it as such.
* `CategoryTheory.Sheaf.isPullback_of_isPullback_hom`, `CategoryTheory.Sheaf.isPullback_hom`: a
  square of sheaves is Cartesian if and only if it is Cartesian in presheaves; the second needs
  sheafification.
* `CategoryTheory.Sheaf.isSheaf_prod`: the product of two sheaves in presheaves is a sheaf. -/

@[expose] public section

open CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory

/-- A commutative square of presheaves is Cartesian if morphisms from representable presheaves lift
uniquely to its vertex. -/
theorem IsPullback.of_forall_yoneda {C : Type u} [Category.{v} C]
    {P X Y Z : Cᵒᵖ ⥤ Type v} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : fst ≫ f = snd ≫ g)
    (h : ∀ ⦃T : C⦄ (a : yoneda.obj T ⟶ X) (b : yoneda.obj T ⟶ Y), a ≫ f = b ≫ g →
      ∃! l : yoneda.obj T ⟶ P, l ≫ fst = a ∧ l ≫ snd = b) :
    IsPullback fst snd f g := by
  refine .of_forall_isPullback_app fun ⟨T⟩ ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w _, fun x y hxy ↦ ?_, fun a b hab ↦ ?_⟩
  · refine yonedaEquiv.symm.injective ((h (yonedaEquiv.symm x ≫ fst) (yonedaEquiv.symm x ≫ snd)
      (by simp only [Category.assoc, w])).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩) <;>
      refine yonedaEquiv.injective ?_ <;>
      simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exacts [hxy.1.symm, hxy.2.symm]
  · obtain ⟨l, ⟨hl, hl'⟩, -⟩ := h (yonedaEquiv.symm a) (yonedaEquiv.symm b)
      (yonedaEquiv.injective (by simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using hab))
    exact ⟨yonedaEquiv l, by rw [← yonedaEquiv_comp, hl, Equiv.apply_symm_apply],
      by rw [← yonedaEquiv_comp, hl', Equiv.apply_symm_apply]⟩

namespace Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Square

variable {W X Y Z : Sheaf J (Type w)} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A square of sheaves of sets that is Cartesian in presheaves is Cartesian in sheaves. -/
theorem isPullback_of_isPullback_hom (h : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback fst snd f g :=
  IsPullback.of_map (sheafToPresheaf J (Type w)) (Sheaf.hom_ext h.w) h

/-- A Cartesian square of sheaves of sets is Cartesian in presheaves. -/
theorem isPullback_hom (h : IsPullback fst snd f g) :
    IsPullback fst.hom snd.hom f.hom g.hom :=
  h.map (sheafToPresheaf J (Type w))

end Square

/-- The product of two sheaves of sets in the category of presheaves is a sheaf. -/
theorem isSheaf_prod (X Y : Sheaf J (Type w)) : Presheaf.IsSheaf J (X.obj ⨯ Y.obj) := by
  apply Sheaf.isSheaf_of_isLimit (F := pair X Y)
    (E := (Cone.postcompose (pairComp X Y (sheafToPresheaf _ (Type w))).inv).obj
      (BinaryFan.mk (prod.fst (X := X.obj) (Y := Y.obj)) prod.snd))
  exact (IsLimit.postcomposeInvEquiv _ _).invFun (prodIsProd X.obj Y.obj)

end Sheaf

end CategoryTheory
