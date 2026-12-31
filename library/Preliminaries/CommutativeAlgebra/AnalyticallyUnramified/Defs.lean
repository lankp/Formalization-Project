/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AnalyticallyUnramified/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Analytically unramified local rings

## Main definitions

* `IsAnalyticallyUnramified`: a local ring is *analytically unramified* if its completion is
  reduced.

## Implementation notes

The ring need not be Noetherian. A prime `p` is
analytically unramified if `R ⧸ p` is.

## References

* [Stacks Project, Tag 032X](https://stacks.math.columbia.edu/tag/032X)
* [Stacks Project, Tag 032Y](https://stacks.math.columbia.edu/tag/032Y)
-/

@[expose] public section

/-- A local ring `R` with maximal ideal `m` is *analytically unramified* if its completion
`lim_n R ⧸ mⁿ` is reduced. -/
@[stacks 032X, sga "1 I 9.4"]
def IsAnalyticallyUnramified (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsReduced (AdicCompletion (IsLocalRing.maximalIdeal R) R)
