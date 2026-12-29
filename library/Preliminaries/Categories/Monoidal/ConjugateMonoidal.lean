/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ConjugateMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Conjugate natural transformations and monoidal structures

Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂` be two adjunctions between monoidal categories in which the left
adjoints are oplax monoidal, the right adjoints lax monoidal, and the structures are compatible
with the adjunctions (`CategoryTheory.Adjunction.IsMonoidal`). A natural transformation
`τ : R₁ ⟶ R₂` and its conjugate `σ : L₂ ⟶ L₁` determine each other. This file proves that if `τ`
is monoidal then `σ` is compatible with the two oplax structures: `σ` commutes with the counit
morphisms `η` and with the comparison morphisms `δ`. When both left adjoints are strong monoidal
this says that `σ` is a monoidal natural transformation.

This is the form in which monoidality of a comparison of left adjoints is proved in practice: the
left adjoints are typically sheafified Kan extensions, about which nothing can be computed
directly, while the right adjoints are restrictions, for which the corresponding identity is a
computation with sections.

## Main results

* `CategoryTheory.NatTrans.isMonoidal_of_η_of_δ`: between strong monoidal functors, a natural
  transformation commuting with `η` and `δ` is monoidal; conversely
  `CategoryTheory.NatTrans.IsMonoidal.app_tensor_comp_δ` and
  `CategoryTheory.NatTrans.IsMonoidal.app_unit_comp_η`.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace NatTrans

/-- Between strong monoidal functors, a natural transformation commuting with the counit
morphisms `η` and the comparison morphisms `δ` of the oplax structures is monoidal. -/
theorem isMonoidal_of_η_of_δ {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal] (σ : F₁ ⟶ F₂)
    (hη : σ.app (𝟙_ C) ≫ η F₂ = η F₁)
    (hδ : ∀ X Y : C, σ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (σ.app X ⊗ₘ σ.app Y)) :
    NatTrans.IsMonoidal σ where
  unit := by
    rw [← cancel_mono (η F₂), Category.assoc, hη, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor X Y := by
    rw [← cancel_mono (δ F₂ X Y), Category.assoc, hδ, Functor.Monoidal.μ_δ_assoc,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A monoidal natural transformation between strong monoidal functors commutes with the
comparison morphisms `δ`. -/
@[reassoc]
theorem IsMonoidal.app_tensor_comp_δ {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal] (σ : F₁ ⟶ F₂)
    [NatTrans.IsMonoidal σ] (X Y : C) :
    σ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (σ.app X ⊗ₘ σ.app Y) := by
  rw [← cancel_epi (μ F₁ X Y), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal natural transformation between strong monoidal functors commutes with the
counit morphisms `η`. -/
@[reassoc]
theorem IsMonoidal.app_unit_comp_η {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal] (σ : F₁ ⟶ F₂)
    [NatTrans.IsMonoidal σ] : σ.app (𝟙_ C) ≫ η F₂ = η F₁ := by
  rw [← cancel_epi (ε F₁), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

end NatTrans

end CategoryTheory
