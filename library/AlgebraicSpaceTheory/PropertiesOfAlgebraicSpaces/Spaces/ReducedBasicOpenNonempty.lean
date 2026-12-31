/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedBasicOpenNonempty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Properties

/-!
# The nonvanishing locus of a function on a reduced scheme

## Main results

* `AlgebraicGeometry.nonempty_basicOpen_of_ne_zero`: a nonzero function on a reduced scheme has
  nonempty nonvanishing locus.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The nonvanishing locus of a nonzero function on a reduced scheme is nonempty.  This is a form of
Mathlib's `AlgebraicGeometry.basicOpen_eq_bot_iff`. -/
theorem nonempty_basicOpen_of_ne_zero (Y : Scheme.{u}) [IsReduced Y] {r : Γ(Y, ⊤)}
    (hr : r ≠ 0) : ((Y.basicOpen r : Y.Opens) : Set Y).Nonempty := by
  by_contra hn
  exact hr (eq_zero_of_basicOpen_eq_bot r ((Opens.not_nonempty_iff_eq_bot _).mp hn))

end AlgebraicGeometry
