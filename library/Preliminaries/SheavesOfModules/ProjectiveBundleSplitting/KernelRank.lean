/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleSplitting/KernelRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare

/-!
# The rank of the kernel of an invertible quotient

Let `q : ℳ ⟶ ℒ` be an epimorphism of modules on a scheme onto an invertible one, with `ℳ`
finite locally free of rank `n`. If its kernel is finite locally free of rank `r` at all, then
`n = r + 1`: the rank is forced, and `r` cannot be anything but `n - 1`.

This is the field `sub_rank` of `DCAG.Divisors.BundleSplittingDatum` reduced to its
rank-free half. What it leaves is local freeness of the kernel with *some* constant rank; the
value of that rank is then not a further assumption.

## Main results

* `DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible`: an
  invertible module on a scheme is finite locally free of rank one, at the spelling of Tag 01CS
  that `DCAG.Divisors.BundleSplittingDatum` uses.

## Implementation notes

**A point of the scheme is an argument.** Rank additivity is read at a stalk, so the statements
inherit the point from
`AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact`. On the projective bundle of a module
of positive rank over a nonempty base the point is available; it is not produced here.

**The two invertibility predicates.** The hypothesis is stated with
`AlgebraicGeometry.SheafOfModules.IsInvertible`, which is what the splitting datum records,
and crossed once to `DCAG.SheafOfModules.IsInvertible`, in which Tag 0B8M's
characterisation of invertibility as finite local freeness of rank one is stated.

## References

* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveBundleSplitting

/-- **An invertible module on a scheme is finite locally free of rank one.** This is clause 2 of
Tag 0B8M, with the Tag 01CS twin crossed once by
`DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry`. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible {P : Scheme.{u}} (L : P.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
  (DCAG.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one P L).mp
    ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL)

end DCAG.ProjectiveBundleSplitting

end
