/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierWeilDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import SchemeTheory.Divisors.ConstantGenericStalk
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Weil divisor of an effective Cartier divisor

Let `X` be a Noetherian integral scheme and let `D ⊆ X` be an effective Cartier divisor, cut
out by an ideal sheaf `I`.  The *Weil divisor of `D`* is the formal sum `Σ v_Z(D) [Z]` over the
prime divisors of `X`, where the coefficient at `Z` with generic point `ξ` is

* `v_Z(D) = 0` when `ξ ∉ D`, and
* `v_Z(D) = length_{𝒪_{X, ξ}} (𝒪_{X, ξ} / (f))` when `ξ ∈ D`, for the nonzerodivisor `f`
  cutting out `D` on an affine open neighbourhood of `ξ`.

Both clauses are instances of one formula: the coefficient is the length of the quotient of the
local ring at `ξ` by the stalk of `I` there, which is the unit ideal exactly when `ξ ∉ D`.  The
coefficient family is finitely supported, so it is a Weil divisor.

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_notMem_support`: the stalk of an ideal
  sheaf is the unit ideal exactly away from its support.

## Implementation notes

The order function `v_Z` of Tag 02AR is `Ring.ord` of Tag 02MD once the stalk ideal is written
as a principal ideal, and the finiteness of the length is Mathlib's `Ring.ord_ne_top`, which
needs the local ring to be Noetherian of dimension at most one — the latter supplied by
`AlgebraicGeometry.PrimeDivisor.ringKrullDim_stalk_genericPoint_eq_one`.  This is not
`AlgebraicGeometry.orderOfVanishingAtPrimeDivisor`, which is the order of a section of an
invertible sheaf along a prime divisor, a different and later construction.

Finite support needs no hypothesis on the ideal sheaf beyond `X` being Noetherian and integral:
a prime divisor with a nonzero coefficient has its generic point in the support of the ideal
sheaf, its underlying closed subset is then an irreducible component of that support because
codimension one leaves no room for a strictly larger proper irreducible closed subset, and a
prime divisor is determined by that subset.  Effective Cartier-ness enters only through the
finiteness of the length, which is what makes the conversion from `ℕ∞` to `ℤ` faithful; so the
hypothesis is retained in the construction even though the term does not use it, because
dropping it would define the Weil divisor of an arbitrary closed subscheme, which is not the
object of Tag 02AR part (5).

A Weil divisor is `AlgebraicGeometry.WeilDivisor`, a locally finite coefficient
family; `AlgebraicGeometry.weilDivisorEquivFinsupp` identifies it with the finite formal linear
combinations, and `weilDivisorEquivFinsupp_effectiveCartierWeilDivisor` reads the construction
below in that form.

## References

* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 0BE2](https://stacks.math.columbia.edu/tag/0BE2)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### The stalk of an ideal sheaf and its support -/

/-- The ideal induced in the local ring at `x` by an ideal sheaf is the unit ideal exactly when
`x` lies outside the support of the sheaf. -/
alias IdealSheafData.stalk_eq_top_iff_notMem_support :=
  DCAG.Divisors.stalk_eq_top_iff_notMem_support

end AlgebraicGeometry

end
