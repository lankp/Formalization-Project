/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Mates and conjugates along `op`

Taking opposites turns an adjunction `L ⊣ R` into `R.op ⊣ L.op` (Mathlib's `Adjunction.op`).  The
mate bijection for the opposite adjunctions undoes the opposite of the mate bijection: the mate of
the opposite of a mate is the opposite of the original 2-cell.  The same holds for conjugates.

## Main definitions

* `CategoryTheory.Functor.adjunctionLeftOp`: a functor from `C` to `Cᵒᵖ` that is adjoint to itself.

## Main results

* `CategoryTheory.mateEquiv_op`: `mateEquiv adj₁.op adj₂.op (mateEquiv adj₁ adj₂ α).op = α.op`.
* `CategoryTheory.conjugateEquiv_op`: the same for `conjugateEquiv`.
-/

@[expose] public section

namespace CategoryTheory

variable {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]

/-- The opposite of an `eqToHom` between functors is an `eqToHom`. -/
theorem NatTrans.op_eqToHom {F G : C ⥤ D} (h : F = G) :
    NatTrans.op (eqToHom h) = eqToHom (congrArg Functor.op h.symm) := by
  subst h
  simp

/-- **A contravariant functor adjoint to itself.**  Let `F` be a functor from `C` to its opposite
category, and `η_X : X ⟶ F F X` morphisms, natural in `X`, with `η_{F X} ≫ F η_X = 𝟙`.  Then `F` is
left adjoint to itself, seen as a functor from the opposite category, with unit and counit `η`. -/
@[simps! unit_app counit_app]
def Functor.adjunctionLeftOp (F : C ⥤ Cᵒᵖ)
    (η : ∀ X, X ⟶ (F.obj (F.obj X).unop).unop)
    (naturality : ∀ {X Y : C} (g : X ⟶ Y), g ≫ η Y = η X ≫ (F.map (F.map g).unop).unop)
    (triangle : ∀ X, η (F.obj X).unop ≫ (F.map (η X)).unop = 𝟙 _) : F ⊣ F.leftOp :=
  Adjunction.mkOfUnitCounit
    { unit := { app := η, naturality := fun _ _ g ↦ naturality g }
      counit :=
        { app := fun X ↦ (η X.unop).op
          naturality := fun _ _ g ↦ Quiver.Hom.unop_inj (naturality g.unop).symm }
      left_triangle := by
        ext X
        simpa using triangle X
      right_triangle := by
        ext X
        simpa using triangle X.unop }

section Mate

variable {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- The mate, with respect to the opposite adjunctions `R₁.op ⊣ L₁.op` and `R₂.op ⊣ L₂.op`, of the
opposite of the mate of `α` is the opposite of `α`. -/
theorem mateEquiv_op (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) :
    mateEquiv adj₁.op adj₂.op
        (TwoSquare.mk H.op R₁.op R₂.op G.op (NatTrans.op (mateEquiv adj₁ adj₂ α))) =
      TwoSquare.mk L₁.op G.op H.op L₂.op (NatTrans.op α) := by
  ext X
  have h := α.naturality (adj₁.unit.app X.unop)
  simp [reassoc_of% h, ← H.map_comp]

end Mate

section Conjugate

variable {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- The conjugate, with respect to the opposite adjunctions `R₁.op ⊣ L₁.op` and
`R₂.op ⊣ L₂.op`, of the opposite of the conjugate of `α` is the opposite of `α`. -/
theorem conjugateEquiv_op (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) :
    conjugateEquiv adj₁.op adj₂.op (NatTrans.op (conjugateEquiv adj₁ adj₂ α)) =
      NatTrans.op α := by
  ext X
  simp

end Conjugate

section Comp

variable {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}

/-- The opposite of a composite adjunction is the composite of the opposite adjunctions, in the
reverse order. -/
theorem Adjunction.comp_op (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) :
    (adj₁.comp adj₂).op = adj₂.op.comp adj₁.op := by
  ext X
  simp

/-- The opposite of the identity adjunction is the identity adjunction. -/
theorem Adjunction.id_op : (Adjunction.id : 𝟭 C ⊣ 𝟭 C).op = Adjunction.id := by
  ext X
  simp

end Comp

end CategoryTheory
