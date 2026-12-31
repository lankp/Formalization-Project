/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/Projective/ResolutionLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The augmentation of a resolution

For a quasi-isomorphism `ε : Q ⟶ Z[0]` from an `ℕ`-indexed chain complex, `Q₁ → Q₀ → Z → 0` is
exact. -/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v u v₂ u₂

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {Z : C} {Q : ChainComplex C ℕ}

/-- For `ε : Q ⟶ Z[0]`, the composite `Q₁ ⟶ Q₀ ⟶ Z` is zero. -/
@[reassoc (attr := simp)]
lemma d_one_zero_comp_f_zero (ε : Q ⟶ (ChainComplex.single₀ C).obj Z) :
    Q.d 1 0 ≫ ε.f 0 = 0 := by
  rw [← ε.comm 1 0, HomologicalComplex.single_obj_d, comp_zero]

/-- If `ε : Q ⟶ Z[0]` is a quasi-isomorphism, then `Q₁ → Q₀ → Z` is exact and `Q₀ → Z` is an
epimorphism. -/
lemma exact₀_and_epi_of_quasiIso (ε : Q ⟶ (ChainComplex.single₀ C).obj Z) [QuasiIso ε] :
    (ShortComplex.mk _ _ (d_one_zero_comp_f_zero ε)).Exact ∧ Epi (ε.f 0) := by
  have h : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map ε) :=
    (ChainComplex.quasiIsoAt₀_iff ε).mp inferInstance
  exact (ShortComplex.quasiIso_iff_of_zeros'
    ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map ε)
    (Q.shape 0 0 (by simp)) rfl rfl).mp h

/-- The augmentation of a resolution is an epimorphism in degree zero. -/
instance epi_f_zero_of_quasiIso (ε : Q ⟶ (ChainComplex.single₀ C).obj Z) [QuasiIso ε] :
    Epi (ε.f 0) :=
  (exact₀_and_epi_of_quasiIso ε).2

end ChainComplex

end
