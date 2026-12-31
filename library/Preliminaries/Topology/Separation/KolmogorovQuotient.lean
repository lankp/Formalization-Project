/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Separation/KolmogorovQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.TypeStar

/-!
# The relation defined by two maps

## Main definitions

* `Function.SourceTargetRel`: the relation on `U` given by the image of `(t, s) : R → U × U`.

## References

* [Stacks Project, Tag 06NA](https://stacks.math.columbia.edu/tag/06NA)
-/

@[expose] public section

namespace Function

/-- The relation on `U` that is the image of `(t, s) : R → U × U`: the points `u` and `u'` are
related if `u = t r` and `u' = s r` for some `r`. -/
def SourceTargetRel {R U : Type*} (s t : R → U) (u u' : U) : Prop :=
  ∃ r : R, t r = u ∧ s r = u'

end Function
