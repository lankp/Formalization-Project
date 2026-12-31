/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/CompOfNatIsoRight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ConjugateNaturality

/-!
# Composition of adjunctions and changes of the right adjoints

Let `L₁ ⊣ P₁` and `L₂ ⊣ P₂` be composable adjunctions, and `P₁ ≅ Q₁`, `P₂ ≅ Q₂`. Changing the right
adjoints and then composing is the same as composing and then changing the composite of the right
adjoints. -/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory

universe v₀ v₁ v₂ u₀ u₁ u₂

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]

/-- The composite of two adjunctions with changed right adjoints is the composite adjunction with
its right adjoint changed along `P₂ ◁ i₁` followed by `i₂ ▷ Q₁`. -/
theorem comp_ofNatIsoRight {L₁ : C₀ ⥤ C₁} {P₁ Q₁ : C₁ ⥤ C₀} {L₂ : C₁ ⥤ C₂} {P₂ Q₂ : C₂ ⥤ C₁}
    (a₁ : L₁ ⊣ P₁) (a₂ : L₂ ⊣ P₂) (i₁ : P₁ ≅ Q₁) (i₂ : P₂ ≅ Q₂) :
    (a₁.ofNatIsoRight i₁).comp (a₂.ofNatIsoRight i₂) =
      (a₁.comp a₂).ofNatIsoRight
        (Functor.isoWhiskerLeft P₂ i₁ ≪≫ Functor.isoWhiskerRight i₂ Q₁) := by
  refine Adjunction.ext (NatTrans.ext (funext fun c ↦ ?_))
  simp only [Adjunction.comp_unit_app, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.trans_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp,
    Category.assoc]
  exact congrArg (fun t ↦ a₁.unit.app c ≫ t) (by simp)

/-- The conjugate between composites of adjunctions with changed right adjoints determines that
between the composites of the original adjunctions, by conjugation with the changes. -/
theorem conjugateEquiv_comp_comp_ofNatIsoRight {E : Type*} [Category E]
    {L₁ : C₀ ⥤ C₁} {P₁ Q₁ : C₁ ⥤ C₀} {L₂ : C₁ ⥤ E} {P₂ Q₂ : E ⥤ C₁}
    {M₁ : C₀ ⥤ C₂} {R₁ T₁ : C₂ ⥤ C₀} {M₂ : C₂ ⥤ E} {R₂ T₂ : E ⥤ C₂}
    (a₁ : L₁ ⊣ P₁) (a₂ : L₂ ⊣ P₂) (b₁ : M₁ ⊣ R₁) (b₂ : M₂ ⊣ R₂)
    (i₁ : P₁ ≅ Q₁) (i₂ : P₂ ≅ Q₂) (j₁ : R₁ ≅ T₁) (j₂ : R₂ ≅ T₂)
    (τ : M₁ ⋙ M₂ ⟶ L₁ ⋙ L₂) (β : Q₂ ⋙ Q₁ ⟶ T₂ ⋙ T₁)
    (hβ : conjugateEquiv ((a₁.ofNatIsoRight i₁).comp (a₂.ofNatIsoRight i₂))
        ((b₁.ofNatIsoRight j₁).comp (b₂.ofNatIsoRight j₂)) τ = β) :
    conjugateEquiv (a₁.comp a₂) (b₁.comp b₂) τ =
      (Functor.isoWhiskerLeft P₂ i₁ ≪≫ Functor.isoWhiskerRight i₂ Q₁).hom ≫ β ≫
        (Functor.isoWhiskerLeft R₂ j₁ ≪≫ Functor.isoWhiskerRight j₂ T₁).inv := by
  rw [comp_ofNatIsoRight, comp_ofNatIsoRight, conjugateEquiv_ofNatIsoRight] at hβ
  exact ((Iso.eq_comp_inv _).mpr ((Iso.inv_comp_eq _).mp hβ)).trans (Category.assoc _ _ _)

end DCAG.CategoryTheory

end
