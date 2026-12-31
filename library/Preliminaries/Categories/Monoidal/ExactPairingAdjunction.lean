/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.Categories.Monoidal.RigidAdjunction

/-!
# The adjunction of an exact pairing

If `X` and `X'` form an exact pairing in a monoidal category, then `- ⊗ X` is left adjoint to
`- ⊗ X'`. The counit `(A ⊗ X') ⊗ X ⟶ A` is given by the evaluation `X' ⊗ X ⟶ 𝟙`.

## Main results

* `CategoryTheory.tensorRightAdjunction_counit_app`: the counit of the adjunction
-/

@[expose] public section

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The counit of the adjunction `- ⊗ X ⊣ - ⊗ X'` of an exact pairing is given by its evaluation. -/
lemma tensorRightAdjunction_counit_app (X X' A : C) [ExactPairing X X'] :
    (tensorRightAdjunction X X').counit.app A
      = (α_ A X' X).hom ≫ A ◁ ε_ X X' ≫ (ρ_ A).hom := by
  rw [← Adjunction.homEquiv_symm_id, tensorRightAdjunction_homEquiv]
  simp [tensorRightHomEquiv]

end CategoryTheory
