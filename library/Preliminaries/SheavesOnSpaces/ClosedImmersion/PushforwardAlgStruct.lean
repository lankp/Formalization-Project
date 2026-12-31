/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/PushforwardAlgStruct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.AlgebraicStructure.Defs

/-!
# Types of algebraic structure with a final object

## Main definitions

* `AlgebraicStructureType.WithFinal`: a final object of a type of algebraic structure whose
  underlying set has one element.

## References

* [Stacks Project, Tag 00AH](https://stacks.math.columbia.edu/tag/00AH)
-/

@[expose] public section

open CategoryTheory.Limits

/-- A final object of a type of algebraic structure whose underlying set has one element. -/
structure AlgebraicStructureType.WithFinal (S : AlgebraicStructureType) where
  /-- The object. -/
  zero : S.C
  /-- It is final. -/
  isTerminal : IsTerminal zero
  /-- Its underlying set has one element. -/
  fZeroUnique : Unique (S.F.obj zero)
