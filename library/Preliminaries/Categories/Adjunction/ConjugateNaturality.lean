/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/ConjugateNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Conjugate transformations and the uniqueness of a left adjoint

For adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂`, `CategoryTheory.conjugateEquiv` is a bijection between
transformations `L₂ ⟶ L₁` and `R₁ ⟶ R₂`. Conjugates are recognized by the bijections of the
adjunctions, are compatible with changes of the right adjoints, and make the uniqueness of a left
adjoint natural. -/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- The component of a conjugate transformation is the transpose of the given transformation
followed by the counit. -/
theorem conjugateEquiv_app_eq {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (τ : L₂ ⟶ L₁) (Y : D) :
    (conjugateEquiv adj₁ adj₂ τ).app Y =
      adj₂.homEquiv (R₁.obj Y) Y (τ.app (R₁.obj Y) ≫ adj₁.counit.app Y) := by
  simp [Adjunction.homEquiv_apply]

/-- If the transpose of `τ.app X ≫ b` under `adj₂` is the transpose of `b` under `adj₁` followed by
`β`, then `β` is the conjugate of `τ`. -/
theorem conjugateEquiv_eq_of_homEquiv {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (τ : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ (X : C) (Y : D) (b : L₁.obj X ⟶ Y),
      adj₂.homEquiv X Y (τ.app X ≫ b) = adj₁.homEquiv X Y b ≫ β.app Y) :
    conjugateEquiv adj₁ adj₂ τ = β := by
  ext Y
  rw [conjugateEquiv_app_eq, h (R₁.obj Y) Y (adj₁.counit.app Y),
    Adjunction.homEquiv_unit, adj₁.right_triangle_components, Category.id_comp]

/-- Changing the right adjoints of two adjunctions along isomorphisms `i₁` and `i₂` conjugates by
`i₁` and `i₂`. -/
theorem conjugateEquiv_ofNatIsoRight {L₁ L₂ : C ⥤ D} {R₁ R₂ R₁' R₂' : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (i₁ : R₁ ≅ R₁') (i₂ : R₂ ≅ R₂') (τ : L₂ ⟶ L₁) :
    conjugateEquiv (adj₁.ofNatIsoRight i₁) (adj₂.ofNatIsoRight i₂) τ =
      i₁.inv ≫ conjugateEquiv adj₁ adj₂ τ ≫ i₂.hom := by
  ext Y
  rw [conjugateEquiv_app_eq, Adjunction.homEquiv_ofNatIsoRight_apply]
  have hc : (adj₁.ofNatIsoRight i₁).counit.app Y =
      L₁.map (i₁.inv.app Y) ≫ adj₁.counit.app Y := rfl
  rw [hc, ← NatTrans.naturality_assoc τ (i₁.inv.app Y),
    Adjunction.homEquiv_naturality_left, ← conjugateEquiv_app_eq]
  simp

/-- Uniqueness of a left adjoint is natural: if the conjugates of `α` and `β` agree, then `α` and
`β` form a commutative square with the comparisons of the left adjoints. -/
theorem leftAdjointUniq_naturality {L₁ L₂ L₁' L₂' : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adjA₁ : L₁ ⊣ R₁) (adjB₁ : L₁' ⊣ R₁) (adjA₂ : L₂ ⊣ R₂) (adjB₂ : L₂' ⊣ R₂)
    (α : L₁ ⟶ L₂) (β : L₁' ⟶ L₂')
    (h : conjugateEquiv adjA₂ adjA₁ α = conjugateEquiv adjB₂ adjB₁ β) :
    α ≫ (Adjunction.leftAdjointUniq adjA₂ adjB₂).hom =
      (Adjunction.leftAdjointUniq adjA₁ adjB₁).hom ≫ β := by
  apply (conjugateEquiv adjB₂ adjA₁).injective
  rw [← conjugateEquiv_comp adjB₂ adjA₂ adjA₁
      (Adjunction.leftAdjointUniq adjA₂ adjB₂).hom α,
    ← conjugateEquiv_comp adjB₂ adjB₁ adjA₁ β
      (Adjunction.leftAdjointUniq adjA₁ adjB₁).hom,
    conjugateEquiv_leftAdjointUniq_hom, conjugateEquiv_leftAdjointUniq_hom,
    Category.id_comp, Category.comp_id, h]

/-- `leftAdjointUniq_naturality` for isomorphisms equal to the comparisons of the left adjoints. -/
theorem leftAdjointUniq_naturality_of_eq {L₁ L₂ L₁' L₂' : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adjA₁ : L₁ ⊣ R₁) (adjB₁ : L₁' ⊣ R₁) (adjA₂ : L₂ ⊣ R₂) (adjB₂ : L₂' ⊣ R₂)
    (e₁ : L₁ ≅ L₁') (e₂ : L₂ ≅ L₂')
    (he₁ : e₁ = Adjunction.leftAdjointUniq adjA₁ adjB₁)
    (he₂ : e₂ = Adjunction.leftAdjointUniq adjA₂ adjB₂)
    (α : L₁ ⟶ L₂) (β : L₁' ⟶ L₂')
    (h : conjugateEquiv adjA₂ adjA₁ α = conjugateEquiv adjB₂ adjB₁ β) :
    α ≫ e₂.hom = e₁.hom ≫ β := by
  subst he₁
  subst he₂
  exact leftAdjointUniq_naturality adjA₁ adjB₁ adjA₂ adjB₂ α β h

end DCAG.CategoryTheory

end
