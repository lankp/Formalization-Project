/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/QuadraticTransformations/PointBlowupChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.F6Rank89.IdealSheafStalk
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.DivisorSum.Basic
public import SchemeTheory.Divisors.EffectiveCartier.SumPullback
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.RegularPullback

/-!
# Sequences of blowups at closed points

Let `X` be a scheme and `T` a set of points of `X`. A *point blowup chain* over `T` is a finite
composition `Xₙ → Xₙ₋₁ → … → X₀ = X` in which each `Xᵢ₊₁ → Xᵢ` is the blowup of `Xᵢ` at a closed
point whose image in `X` lies in `T`; the reduced closed subscheme supported at a closed point
`x` is the vanishing ideal sheaf of `{x}`, so this blowup is the blowup in that ideal sheaf.
Chains compose, and the inverse image of an effective Cartier divisor along a chain is again an
effective Cartier divisor.

Principalizing a quasi-coherent sheaf of ideals supported on a finite set of closed points whose
local rings are regular of dimension two is an induction on the total colength: if one blowup at
a point of the support splits the pulled-back ideal as a power of the exceptional divisor times
an ideal of strictly smaller total colength, then iterating produces a chain along which the
ideal becomes invertible.

Such a chain also dominates any proper morphism `Y → X` which is an isomorphism over the
complement of the finite set: principalizing the centre of a blowup that dominates `Y` makes the
composite morphism to `X` factor through `Y`, by the universal property of blowing up.

## Implementation notes

The local splitting at a point of the support is an argument of the induction here: it is the
content of [Stacks, Tag 0AGT](https://stacks.math.columbia.edu/tag/0AGT), the local statement for
a regular two-dimensional local ring, proved downstream as
`DCAG.ResolutionOfSurfaces.pointBlowupDescent`. The recursion on the total colength, the
composition of the chains it produces, and the invertibility of the resulting inverse image are
proved here; [Stacks, Tag 0AHH] itself is
`DCAG.ResolutionOfSurfaces.exists_pointBlowupChain_principalizing`.

The dominating result takes a second argument: the existence of a `U`-admissible blowup of `X`
dominating a proper morphism which is an isomorphism over `U`, which is
[Stacks, Tag 081T](https://stacks.math.columbia.edu/tag/081T), proved over a Noetherian base as
`DCAG.ResolutionOfSurfaces.exists_isAdmissibleBlowup_dominating_of_isNoetherian`;
[Stacks, Tag 0AHI] itself is
`DCAG.ResolutionOfSurfaces.exists_pointBlowupChain_factorization_of_isProper`. Admissibility is
`DCAG.Blowup.IsAdmissibleBlowup`, and the morphism from the chain to that blowup is produced by
the universal property of blowing up,
[Stacks, Tag 0806](https://stacks.math.columbia.edu/tag/0806).

Invertibility of a sheaf of ideals is `DCAG.Divisors.IsEffectiveCartierDivisor`, and the
`d`-fold multiple `dE` of the exceptional divisor is the `d`-th power of
`AlgebraicGeometry.exceptionalIdeal`. Finite sets of points are `Finset`s, so that the total
colength is a `Finset` sum; points off the support contribute nothing to it, their stalk being
the unit ideal.

## References

* [Stacks Project, Tag 0AHH](https://stacks.math.columbia.edu/tag/0AHH)
* [Stacks Project, Tag 0AHI](https://stacks.math.columbia.edu/tag/0AHI)
* [Stacks Project, Tag 081T](https://stacks.math.columbia.edu/tag/081T)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.ResolutionOfSurfaces

/-- A scheme proper over a Noetherian scheme is Noetherian. -/
public theorem isNoetherian_of_isProper_over_noetherian {A B : Scheme.{u}} [IsNoetherian B]
    (f : A ⟶ B) [IsProper f] : IsNoetherian A := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  constructor

end DCAG.ResolutionOfSurfaces

end
