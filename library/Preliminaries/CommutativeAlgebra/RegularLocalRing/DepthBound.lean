/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/DepthBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic

/-!
# The depth of a regular local ring is its Krull dimension

A regular local ring is Cohen–Macaulay: its depth along the maximal ideal equals its Krull
dimension. That is `Module.IsMaximalCohenMacaulay R R`, the second conclusion of
`IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay`
([Stacks, Tag 00NQ]). This file records the equality on its own, and the lower bound on the
depth that it gives, which is what the depth hypotheses of the Enriques–Severi–Zariski theorems
are stated with.

## Main results

* `IsRegularLocalRing.depth_eq_ringKrullDim`: `depth_𝔪(R) = dim R` for `R` regular local.

## Implementation notes

`Module.depth` takes values in `ℕ∞` and `ringKrullDim` in `WithBot ℕ∞`, so the equality is
stated in `WithBot ℕ∞` — that is how `Module.IsMaximalCohenMacaulay` is defined — while the
bounds are stated in `ℕ∞`, which is where the consumers want them. The two are related by
`WithBot.coe_le_coe`.

The derivation of the bound at `2` existed only inside the proof of
`Module.free_of_isReflexive_of_ringKrullDim_le_two`
(`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RegularDimensionTwo.lean`), where it is taken
at `dim R = 2` exactly; nothing in the repository stated it as a lemma, or for a lower bound.

## References

* [Stacks Project, Tag 00NQ](https://stacks.math.columbia.edu/tag/00NQ)
* [Stacks Project, Tag 00NF](https://stacks.math.columbia.edu/tag/00NF)
-/

@[expose] public section

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

/-- **A regular local ring is Cohen–Macaulay**: its depth along the maximal ideal is its Krull
dimension, [Stacks, Tag 00NQ]. -/
theorem depth_eq_ringKrullDim :
    ((Module.depth R (IsLocalRing.maximalIdeal R) R : ℕ∞) : WithBot ℕ∞) = ringKrullDim R :=
  (isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2

end IsRegularLocalRing

end
