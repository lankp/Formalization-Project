/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomEquivalenceTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Naturality of a tensor-hom bijection

Let `H` be an internal hom and `T` a tensor product on a category, with bijections
`Hom(A, H(B, C)) ≃ Hom(T(A, B), C)`.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose.CurriedTargetNatural`: the
  bijections are natural in `C`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose

universe v₁ u₁ v₂ u₂

/-! ### Naturality in the target -/

section CurriedClauses

variable {D : Type*} [Category D] (H : Dᵒᵖ ⥤ D ⥤ D) (T : D × D ⥤ D)
  (e : ∀ A B C : D, (A ⟶ (H.obj (op B)).obj C) ≃ (T.obj (A, B) ⟶ C))

/-- The bijections `e : Hom(A, H(B, C)) ≃ Hom(T(A, B), C)` are natural in `C`. -/
def CurriedTargetNatural : Prop :=
  ∀ (A B C C' : D) (φ : C ⟶ C') (ψ : A ⟶ (H.obj (op B)).obj C),
    e A B C' (ψ ≫ (H.obj (op B)).map φ) = e A B C ψ ≫ φ

/-- The uncurrying of a bifunctor `F` sends `φ ×ₘ 𝟙 B` to `(F.map φ).app B`. -/
theorem uncurryObj_map_mkHom_id {C₁ D₁ E₁ : Type*} [Category C₁] [Category D₁] [Category E₁]
    (F : C₁ ⥤ D₁ ⥤ E₁) {A A' : C₁} (φ : A ⟶ A') (B : D₁) :
    (Functor.uncurry.obj F).map (φ ×ₘ 𝟙 B) = (F.map φ).app B := by
  simp [Functor.uncurry]

end CurriedClauses

end DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose

end
