/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/Minus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Preliminaries.Tags.StacksAttribute

/-!
# Bounded above cochain complexes

## Main definitions

* `CochainComplex.minus`: the property of a `ℤ`-indexed cochain complex `K` that `K ⁿ = 0` for all
  large `n`; the counterpart of Mathlib's `CochainComplex.plus`.

## References

* [Stacks Project, Tag 013H](https://stacks.math.columbia.edu/tag/013H)
-/

open CategoryTheory Limits

@[expose] public section

namespace CochainComplex

variable (C : Type*) [Category C] [HasZeroMorphisms C]

/-- The property of cochain complexes `K` that `K ⁿ = 0` for all large `n`. -/
@[stacks 013H "(3) bounded above complexes", ega "0 11.2.1" "bounded above"]
def minus : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ ∃ (n : ℤ), K.IsStrictlyLE n

variable {C} in
/-- A complex is bounded above if and only if it is strictly concentrated in degrees at most some
`n`. -/
lemma minus_iff (K : CochainComplex C ℤ) :
    CochainComplex.minus C K ↔ ∃ (n : ℤ), K.IsStrictlyLE n :=
  Iff.rfl

end CochainComplex

end
