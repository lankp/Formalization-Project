/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/ConjugateHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Iso

/-!
# Conjugating a morphism by a comparison of a functor with a composite

Let `P₁ : C ⥤ D₁`, `P₂ : C ⥤ D₂` and `L : D₁ ⥤ D₂` be functors and `e : P₂ ≅ P₁ ⋙ L`. The conjugate
of a morphism `α : P₁ M ⟶ P₁ N` is the morphism `P₂ M ⟶ P₂ N` that corresponds to `L α` under `e`.
An example is the base change of a morphism of modules. -/

@[expose] public section

namespace CategoryTheory.Functor

variable {C : Type*} {D₀ : Type*} {D₁ : Type*} {D₂ : Type*}
  [Category* C] [Category* D₀] [Category* D₁] [Category* D₂]

/-- The conjugate of a morphism `α : P₁ M ⟶ P₁ N` by a comparison `e : P₂ ≅ P₁ ⋙ L`: the image
of `α` under `L`, read through `e` at both ends. -/
def conjHom {P₁ : C ⥤ D₁} {P₂ : C ⥤ D₂} {L : D₁ ⥤ D₂} (e : P₂ ≅ P₁ ⋙ L) {M N : C}
    (α : P₁.obj M ⟶ P₁.obj N) : P₂.obj M ⟶ P₂.obj N :=
  e.hom.app M ≫ L.map α ≫ e.inv.app N

/-- If the comparison `c : P₂ ≅ P₀ ⋙ L` factors through comparisons `c₁ : P₁ ≅ P₀ ⋙ L₁` and
`c₂ : P₂ ≅ P₁ ⋙ L₂` and an identification `τ : L ≅ L₁ ⋙ L₂`, then conjugating by `c` is conjugating
by `c₁` and then by `c₂`. -/
theorem conjHom_comp {P₀ : C ⥤ D₀} {P₁ : C ⥤ D₁} {P₂ : C ⥤ D₂}
    {L₁ : D₀ ⥤ D₁} {L₂ : D₁ ⥤ D₂} {L : D₀ ⥤ D₂}
    (c₁ : P₁ ≅ P₀ ⋙ L₁) (c₂ : P₂ ≅ P₁ ⋙ L₂) (c : P₂ ≅ P₀ ⋙ L) (τ : L ≅ L₁ ⋙ L₂)
    (hfac : c = (c₂ ≪≫ isoWhiskerRight c₁ L₂ ≪≫ associator P₀ L₁ L₂) ≪≫
      (isoWhiskerLeft P₀ τ).symm)
    {M N : C} (α : P₀.obj M ⟶ P₀.obj N) :
    conjHom c α = conjHom c₂ (conjHom c₁ α) := by
  subst hfac
  simp only [conjHom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    NatTrans.comp_app, isoWhiskerRight_hom, isoWhiskerRight_inv, whiskerRight_app,
    isoWhiskerLeft_hom, isoWhiskerLeft_inv, whiskerLeft_app, associator_hom_app,
    associator_inv_app, Category.id_comp, Category.assoc, Functor.map_comp]
  rw [← reassoc_of% (τ.inv.naturality α)]
  simp

end CategoryTheory.Functor

end
