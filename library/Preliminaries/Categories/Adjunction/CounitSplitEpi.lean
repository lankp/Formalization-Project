/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/CounitSplitEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Splitting the counit of an adjunction

For an adjunction `L ⊣ R`, the counit at `Y` is a split epimorphism as soon as `Y` is a retract of
an object isomorphic to `L (R Y)`, by any morphisms. -/

@[expose] public section

open CategoryTheory

namespace DCAG.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- If `Y` is isomorphic to a retract of an object isomorphic to `L.obj (R.obj Y)`, then the counit
at `Y` is a split epimorphism. Its section is `L` of the transpose of the retraction, after the
section. -/
noncomputable def splitEpiCounitOfIsoRetract (adj : L ⊣ R) {Y W M : D}
    (θ : L.obj (R.obj Y) ≅ W) (ψ : M ≅ Y) (σ : M ⟶ W) (η : W ⟶ M) (h : σ ≫ η = 𝟙 M) :
    SplitEpi (adj.counit.app Y) where
  section_ := (ψ.inv ≫ σ ≫ θ.inv) ≫ L.map (adj.homEquiv _ _ (θ.hom ≫ η ≫ ψ.hom))
  id := by
    have := (adj.homEquiv (R.obj Y) Y).symm_apply_apply (θ.hom ≫ η ≫ ψ.hom)
    rw [Adjunction.homEquiv_counit] at this
    simp [this, reassoc_of% h]

end DCAG.Adjunction

end
