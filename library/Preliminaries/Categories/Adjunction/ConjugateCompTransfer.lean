/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/ConjugateCompTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Conjugates and a change of the right adjoint
-/

@[expose] public section

open CategoryTheory

universe v₀ v₁ v₂ u₀ u₁ u₂

namespace DCAG.CategoryTheory

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]

/-! ### The conjugate calculus for a change of the right adjoint -/

section OfNatIsoRight

variable {L L' : C₀ ⥤ C₁} {R R' : C₁ ⥤ C₀} {T T' : C₁ ⥤ C₀}

/-- For an isomorphism `e : R ≅ R'` of right adjoints, `e.hom` is the conjugate of the identity of
the left adjoint, with the original adjunction first. -/
theorem conjugateEquiv_ofNatIsoRight_hom (adj : L ⊣ R) (e : R ≅ R') :
    conjugateEquiv adj (adj.ofNatIsoRight e) (𝟙 L) = e.hom := by
  have h := conjugateEquiv_comm adj (adj.ofNatIsoRight e) (α := 𝟙 L) (β := 𝟙 L)
    (Category.comp_id _)
  rw [conjugateEquiv_ofNatIsoRight_id] at h
  exact ((Iso.comp_inv_eq e).mp h).trans (Category.id_comp _)

/-- Changing the right adjoint of the second adjunction along `e` composes the conjugate with
`e.hom`. -/
theorem conjugateEquiv_ofNatIsoRight_right (adj₁ : L ⊣ R) (adj₂ : L' ⊣ T) (e : T ≅ T')
    (α : L' ⟶ L) :
    conjugateEquiv adj₁ (adj₂.ofNatIsoRight e) α = conjugateEquiv adj₁ adj₂ α ≫ e.hom := by
  have h := conjugateEquiv_comp adj₁ adj₂ (adj₂.ofNatIsoRight e) α (𝟙 L')
  rw [conjugateEquiv_ofNatIsoRight_hom, Category.id_comp] at h
  exact h.symm

/-- Changing the right adjoint of the first adjunction along `e` precomposes the conjugate with
`e.inv`. -/
theorem conjugateEquiv_ofNatIsoRight_left (adj₁ : L ⊣ R) (e : R ≅ R') (adj₂ : L' ⊣ T)
    (α : L' ⟶ L) :
    conjugateEquiv (adj₁.ofNatIsoRight e) adj₂ α = e.inv ≫ conjugateEquiv adj₁ adj₂ α := by
  have h := conjugateEquiv_comp (adj₁.ofNatIsoRight e) adj₁ adj₂ (𝟙 L) α
  rw [conjugateEquiv_ofNatIsoRight_id, Category.comp_id] at h
  exact h.symm

end OfNatIsoRight

end DCAG.CategoryTheory

end
