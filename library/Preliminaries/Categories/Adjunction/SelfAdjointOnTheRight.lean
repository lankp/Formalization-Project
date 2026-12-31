/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Opposites

/-!
# Contravariant functors that are self-adjoint on the right

Let `F : Cᵒᵖ ⥤ C ⥤ C` be a bifunctor and `E` an object. If there are natural bijections
`Hom(K, F(A, E)) ≃ Hom(A, F(K, E))`, then the functor `F(-, E) : Cᵒᵖ ⥤ C` is right adjoint to its
opposite `C ⥤ Cᵒᵖ`.

## Main definitions

* `CategoryTheory.Adjunction.rightOpOfSwap`: the adjunction.
-/

@[expose] public section

open Opposite

namespace CategoryTheory.Adjunction

variable {C : Type*} [Category* C]

/-- If there are bijections `Hom(K, F(A, E)) ≃ Hom(A, F(K, E))`, natural in `K` and `A`, then the
functor `F(-, E) : Cᵒᵖ ⥤ C` is right adjoint to its opposite. -/
def rightOpOfSwap (F : Cᵒᵖ ⥤ C ⥤ C) (E : C)
    (e : ∀ K A : C, (K ⟶ (F.obj (op A)).obj E) ≃ (A ⟶ (F.obj (op K)).obj E))
    (he : ∀ {K K' A A' : C} (k : K' ⟶ K) (a : A' ⟶ A) (h : K ⟶ (F.obj (op A)).obj E),
      e K' A' (k ≫ h ≫ (F.map a.op).app E) = a ≫ e K A h ≫ (F.map k.op).app E) :
    (F.flip.obj E).rightOp ⊣ F.flip.obj E :=
  mkOfHomEquiv
    { homEquiv := fun K A ↦ (opEquiv _ _).trans (e A.unop K)
      homEquiv_naturality_left_symm := fun {K' K A} k h ↦ by
        obtain ⟨g, rfl⟩ := (e A.unop K).surjective h
        refine (Equiv.symm_apply_eq _).2 ?_
        have := he (𝟙 A.unop) k g
        rw [op_id, F.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp] at this
        simpa [opEquiv] using this.symm
      homEquiv_naturality_right := fun {K A A'} g a ↦ by
        simpa [opEquiv] using he a.unop (𝟙 K) g.unop }

end CategoryTheory.Adjunction

end
