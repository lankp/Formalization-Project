/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/UniqueComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Uniqueness of a left adjoint and composition of adjunctions

Let `F₀₁ ⊣ G₁₀`, `F₁₂ ⊣ G₂₁` and `F₀₂ ⊣ G₂₀` be adjunctions and `e : G₂₁ ⋙ G₁₀ ≅ G₂₀`. The
isomorphism `F₀₁ ⋙ F₁₂ ≅ F₀₂` given by the uniqueness of a left adjoint is
`CategoryTheory.Adjunction.leftAdjointCompIso`, for which Mathlib has the coherences of a
pseudofunctor. -/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₂ C₃ : Type*} [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]

section

variable {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₀₂ : C₀ ⥤ C₂}
  {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₂₀ : C₂ ⥤ C₀}

/-- The isomorphism `F₀₁ ⋙ F₁₂ ≅ F₀₂` given by the uniqueness of a left adjoint is
`CategoryTheory.Adjunction.leftAdjointCompIso`. -/
theorem leftAdjointUniq_ofNatIsoRight_comp (adj₀₁ : F₀₁ ⊣ G₁₀) (adj₁₂ : F₁₂ ⊣ G₂₁)
    (adj₀₂ : F₀₂ ⊣ G₂₀) (e : G₂₁ ⋙ G₁₀ ≅ G₂₀) :
    leftAdjointUniq ((adj₀₁.comp adj₁₂).ofNatIsoRight e) adj₀₂ =
      leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂ e := by
  refine Iso.ext ((conjugateEquiv adj₀₂ (adj₀₁.comp adj₁₂)).injective ?_)
  rw [DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom]
  simp [leftAdjointCompIso]

end

/-- Reading an adjunction through the identity isomorphism of its right adjoint returns the
adjunction. -/
theorem ofNatIsoRight_refl {L : C₀ ⥤ C₁} {R : C₁ ⥤ C₀} (adj : L ⊣ R) :
    adj.ofNatIsoRight (Iso.refl R) = adj := by
  apply Adjunction.ext
  simp [Adjunction.ofNatIsoRight]

end CategoryTheory.Adjunction

end
