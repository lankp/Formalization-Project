/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GlobalDimension/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Global dimension of a ring

## Main definitions

* `ringGlobalDimension`: the supremum of the projective dimensions of all modules over a ring.

## Implementation notes

`ringGlobalDimension` is an `abbrev`, so that the lemmas on `⨆` apply to it. Its value is in
`WithBot ℕ∞`, as for `ringKrullDim`: it is `⊥` for the zero ring, and `R` has finite global
dimension if and only if it is not `⊤`. The modules are left modules in the universe of `R`.

## References

* [Stacks Project, Tag 00O6](https://stacks.math.columbia.edu/tag/00O6)
-/

@[expose] public section

universe u

open CategoryTheory in
/-- The global dimension of a ring `R`: the supremum of the projective dimensions of all
`R`-modules. It is `⊥` for the zero ring. -/
@[stacks 00O6]
noncomputable abbrev ringGlobalDimension (R : Type u) [Ring R] : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{u} R, projectiveDimension M
