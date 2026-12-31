/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RestrictionExact/MateFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Commuting squares of left adjoints

* `DCAG.CategoryTheory.leftAdjointsCommOfRightAdjointsComm`: if a square of right adjoints commutes
  up to isomorphism, so does the square of left adjoints. -/

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace DCAG.CategoryTheory

variable {A : Type u₁} {B : Type u₂} {B' : Type u₃} {E : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} B'] [Category.{v₄} E]

/-- If a square of right adjoints commutes up to isomorphism, so does the square of their left
adjoints. -/
noncomputable def leftAdjointsCommOfRightAdjointsComm {L₁ : B ⥤ A} {R₁ : A ⥤ B} {L₂ : E ⥤ B}
    {R₂ : B ⥤ E} {L₃ : B' ⥤ A} {R₃ : A ⥤ B'} {L₄ : E ⥤ B'} {R₄ : B' ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) : L₂ ⋙ L₁ ≅ L₄ ⋙ L₃ :=
  Adjunction.leftAdjointUniq ((adj₂.comp adj₁).ofNatIsoRight e) (adj₄.comp adj₃)

end DCAG.CategoryTheory

end
