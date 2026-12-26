/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Conjugates of adjunctions restricted to a full subcategory

Let `i : C ⥤ D` be fully faithful with right adjoint `Q`, and let `T ⊣ H` be an adjunction of
endofunctors of `D` such that `T` restricts to `L : C ⥤ C`.  Then `L ⊣ i ⋙ H ⋙ Q`.  This file shows
that conjugation of natural transformations is compatible with this restriction.

## Main results

* `CategoryTheory.Adjunction.conjugateEquiv_restrictFullyFaithful_comp`: the conjugate of the
  restriction of `α : T₂ ⟶ T₁` is induced by the conjugate `H₁ ⟶ H₂` of `α`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {i : C ⥤ D} {Q : D ⥤ C}

/-- Let `i : C ⥤ D` be fully faithful with right adjoint `Q`, and let `T₁ ⊣ H₁` and `T₂ ⊣ H₂` be
adjunctions of endofunctors of `D` such that `T₁` and `T₂` restrict to `L₁` and `L₂` on `C`.  If
`β : L₂ ⟶ L₁` is the restriction of `α : T₂ ⟶ T₁`, then the conjugate of `β` for the restricted
adjunctions `L₁ ⊣ i ⋙ H₁ ⋙ Q` and `L₂ ⊣ i ⋙ H₂ ⋙ Q` is `i ⋙ α' ⋙ Q`, where `α' : H₁ ⟶ H₂` is the
conjugate of `α`. -/
theorem conjugateEquiv_restrictFullyFaithful_comp (hi : i.FullyFaithful) (adj : i ⊣ Q)
    {T₁ T₂ H₁ H₂ : D ⥤ D} (t₁ : T₁ ⊣ H₁) (t₂ : T₂ ⊣ H₂) {L₁ L₂ : C ⥤ C}
    (c₁ : 𝟭 C ⋙ i ⋙ T₁ ≅ L₁ ⋙ i) (c₂ : 𝟭 C ⋙ i ⋙ T₂ ≅ L₂ ⋙ i)
    (α : T₂ ⟶ T₁) (β : L₂ ⟶ L₁)
    (h : ∀ X, c₂.hom.app X ≫ i.map (β.app X) = α.app (i.obj X) ≫ c₁.hom.app X) :
    conjugateEquiv
        ((adj.comp t₁).restrictFullyFaithful (Functor.FullyFaithful.id C) hi c₁
          (R := i ⋙ H₁ ⋙ Q) (Functor.rightUnitor _).symm)
        ((adj.comp t₂).restrictFullyFaithful (Functor.FullyFaithful.id C) hi c₂
          (R := i ⋙ H₂ ⋙ Q) (Functor.rightUnitor _).symm) β =
      Functor.whiskerLeft i (Functor.whiskerRight (conjugateEquiv t₁ t₂ α) Q) := by
  ext Y
  apply ((adj.comp t₂).restrictFullyFaithful (Functor.FullyFaithful.id C) hi c₂
          (R := i ⋙ H₂ ⋙ Q) (Functor.rightUnitor _).symm).homEquiv _ _ |>.symm.injective
  apply hi.map_injective
  have h1 := (adj.comp t₁).map_restrictFullyFaithful_counit_app (Functor.FullyFaithful.id C) hi c₁
          (R := i ⋙ H₁ ⋙ Q) (Functor.rightUnitor _).symm Y
  have h2 := (adj.comp t₂).map_restrictFullyFaithful_counit_app (Functor.FullyFaithful.id C) hi c₂
          (R := i ⋙ H₂ ⋙ Q) (Functor.rightUnitor _).symm Y
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit,
    Functor.map_comp, Functor.map_comp, h1, h2]
  have h3 := conjugateEquiv_counit t₁ t₂ α (i.obj Y)
  have h4 := h (Q.obj (H₁.obj (i.obj Y)))
  have h5 : i.map (β.app (Q.obj (H₁.obj (i.obj Y)))) ≫ c₁.inv.app (Q.obj (H₁.obj (i.obj Y))) =
      c₂.inv.app (Q.obj (H₁.obj (i.obj Y))) ≫ α.app (i.obj (Q.obj (H₁.obj (i.obj Y)))) := by
    rw [← cancel_epi (c₂.hom.app _), ← cancel_mono (c₁.hom.app _)]
    simpa using h4
  have h6 := c₂.inv.naturality (Q.map ((conjugateEquiv t₁ t₂ α).app (i.obj Y)))
  dsimp at h6 ⊢
  rw [reassoc_of% h5, reassoc_of% h6]
  simp only [Functor.map_id, Category.id_comp, comp_counit_app]
  rw [← NatTrans.naturality_assoc, ← h3, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    adj.counit_naturality]

end CategoryTheory.Adjunction
