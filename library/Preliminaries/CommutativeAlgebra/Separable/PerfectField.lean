/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/Separable/PerfectField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Separable.Defs

/-!
# Extensions of a perfect field

## Main results

* `Algebra.isSeparableExtension_of_perfectField`: every extension of a perfect field is separable.
-/

@[expose] public section

/-- Every field extension of a perfect field is separable. -/
lemma Algebra.isSeparableExtension_of_perfectField (k K : Type*) [Field k] [Field K]
    [Algebra k K] [PerfectField k] : Algebra.IsSeparableExtension k K where
  isSeparablyGenerated K' := by
    intro _
    obtain ⟨s, hs, H⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K'
    exact ⟨(s : Set K'), hs, H⟩
