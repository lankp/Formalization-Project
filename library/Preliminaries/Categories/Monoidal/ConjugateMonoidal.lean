/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ConjugateMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Conjugate natural transformations and monoidal structures

Transformations of strong monoidal functors are monoidal if and only if they commute with the
counits `η` and the comparison morphisms `δ` of the oplax structures. -/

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
