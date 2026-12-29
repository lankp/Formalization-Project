/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.Categories.Monoidal.RigidAdjunction

/-!
# The internal hom out of a dualizable object is tensoring by its dual

Let `C` be a braided monoidal closed category and let `X` be an object admitting a dual, i.e.
let `X` and `X'` form an exact pairing. Then `- ⊗ X'` and `X ⟶[C] -` are both right adjoint to
`- ⊗ X` — the first by `CategoryTheory.tensorRightAdjunction`, the second by
`CategoryTheory.tensorRightIhomAdjunction` — so they are canonically isomorphic:

`(X ⟶[C] A) ≅ A ⊗ X'`.

This is the identification that makes the internal hom out of a dualizable object computable, and
it specialises at `A = 𝟙_ C` to `CategoryTheory.rightDualIsoIhomUnit`.

## Main results

* `CategoryTheory.tensorRightIhomAdjunction_homEquiv_symm` and
  `CategoryTheory.tensorRightAdjunction_counit_app` are the two unfoldings it is assembled from:
  the hom-set bijection of `tensorRightIhomAdjunction` is uncurrying precomposed with the
  braiding, and the counit of `tensorRightAdjunction` is the evaluation of the pairing.

## Implementation notes

`CategoryTheory.rightDualIsoIhomUnit` in
`Preliminaries.Categories.Monoidal.Rigid` is the case `A = 𝟙_ C` of this isomorphism, and is
built the same way; it is left as it stands rather than re-derived here, so that nothing
depending on it changes.

Only `BraidedCategory` is needed, not `SymmetricCategory`: the braiding enters through
`CategoryTheory.tensorRightIhomAdjunction`, which rewrites the closed structure's adjunction
`- ⊗ X ⊣ (X ⟶[C] -)` from the left-tensoring convention of `MonoidalClosed` to the
right-tensoring convention of `tensorRightAdjunction`.

## References

* [Stacks Project, Tag 0FFR](https://stacks.math.columbia.edu/tag/0FFR)
* [Stacks Project, Tag 0GWJ](https://stacks.math.columbia.edu/tag/0GWJ)
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed

noncomputable section

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]

omit [BraidedCategory C] [MonoidalClosed C] in
/-- The counit of the adjunction attached to an exact pairing is the evaluation of the pairing. -/
lemma tensorRightAdjunction_counit_app (X X' A : C) [ExactPairing X X'] :
    (tensorRightAdjunction X X').counit.app A
      = (α_ A X' X).hom ≫ A ◁ ε_ X X' ≫ (ρ_ A).hom := by
  rw [← Adjunction.homEquiv_symm_id, tensorRightAdjunction_homEquiv]
  simp [tensorRightHomEquiv]

end CategoryTheory
