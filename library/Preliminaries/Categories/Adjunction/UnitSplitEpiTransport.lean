/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/UnitSplitEpiTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Splitting the unit of an adjunction

Whether the unit `x ⟶ R (L x)` of an adjunction is a split epimorphism depends only on `L` up to
isomorphism. -/

@[expose] public section

open CategoryTheory

namespace DCAG.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A morphism whose composite with an isomorphism is a split epimorphism is a split epimorphism. -/
noncomputable def splitEpiOfCompIsIso {A A' A'' : C} (u : A ⟶ A') (θ : A' ⟶ A'') [IsIso θ]
    (h : SplitEpi (u ≫ θ)) : SplitEpi u where
  section_ := θ ≫ h.section_
  id := by
    rw [← cancel_mono θ, Category.id_comp, Category.assoc, Category.assoc, h.id, Category.comp_id]

/-- If the unit of `L' ⊣ R'` at `x` is a split epimorphism and `L ≅ L'`, then so is the unit of
`L ⊣ R` at `x`. -/
noncomputable def splitEpiUnitOfSplitEpiUnitOfIsoLeft {L L' : C ⥤ D} {R R' : D ⥤ C}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (iso : L ≅ L') (x : C)
    (h : SplitEpi (adj'.unit.app x)) : SplitEpi (adj.unit.app x) :=
  splitEpiOfCompIsIso _ (R.map (iso.hom.app x) ≫
      ((adj.ofNatIsoLeft iso).rightAdjointUniq adj').hom.app (L'.obj x)) <| by
    rwa [← Category.assoc, show adj.unit.app x ≫ R.map (iso.hom.app x) =
      (adj.ofNatIsoLeft iso).unit.app x from rfl,
      CategoryTheory.Adjunction.unit_rightAdjointUniq_hom_app]

end DCAG.Adjunction

end
