/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/FieldTheory/IntermediateField/Adjoin/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the docstrings.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# The image of the top intermediate field

## Main results

* `IntermediateField.map_top_of_surjective`: the image of `⊤` under a surjective homomorphism is
  `⊤`.
-/

@[expose] public section

/-- The image of the top intermediate field under a surjective homomorphism is the top intermediate
field. -/
theorem IntermediateField.map_top_of_surjective
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] {f : K →ₐ[k] L} (hf : Function.Surjective f) :
    IntermediateField.map f ⊤ = ⊤ := by
  rwa [← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top]
