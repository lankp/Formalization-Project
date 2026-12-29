/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Witnesses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Rings that are Cohen–Macaulay: constructors and concrete witnesses

`IsCohenMacaulayLocalRing` is the predicate on a Noetherian local ring asserting that it is a
Cohen–Macaulay module over itself. The library proves a great deal *about* it — equivalences with
`Module.IsMaximalCohenMacaulay`, transport along ring isomorphisms, open immersions and étale
maps, descent to and from fibre stalks — but every one of those results either restates the
predicate or carries it in a hypothesis, so none of them exhibits a single ring satisfying it.
This file supplies the missing direction: theorems whose hypotheses do not mention
Cohen–Macaulayness and whose conclusion is `IsCohenMacaulayLocalRing`.

## Main results

Constructors, taking data that says nothing about depth to a Cohen–Macaulay conclusion:

* `IsRegularLocalRing.isCohenMacaulayLocalRing`: a regular local ring is Cohen–Macaulay, in every
  dimension. This is the composite of the Cohen–Macaulay clause of
  `IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay` with
  the bridge `isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay`.

Concrete witnesses, with their dimensions:

* `Field.isCohenMacaulayLocalRing`: every field is Cohen–Macaulay. Dimension `0`.
* `MvPowerSeries.isCohenMacaulayLocalRing`: `k[[x₁, …, x_n]]` over a field is Cohen–Macaulay, for
  every `n`. Its dimension is `n`, by `MvPowerSeries.ringKrullDim_eq`.

## What this file does and does not inhabit

It inhabits `IsCohenMacaulayLocalRing`, the ring-level predicate, at rings of every finite Krull
dimension. It does **not** inhabit the morphism-level predicates
`AlgebraicGeometry.Scheme.Hom.IsCohenMacaulayAt` and
`AlgebraicGeometry.Scheme.Hom.IsCohenMacaulay`, which conjoin flatness at a point with
Cohen–Macaulayness of a fibre stalk; nothing here exhibits a morphism of schemes satisfying
either, and the results of this file are not enough on their own to do so, since they say nothing
about the stalks of the fibres of a morphism.

## Implementation notes

The zero ring is not an alternative source of witnesses, and the degenerate reading of the
predicate is unavailable: `IsLocalRing` extends `Nontrivial`, so `IsCohenMacaulayLocalRing` cannot
even be stated for the zero ring. Nor is the `0` of `Field.isCohenMacaulayLocalRing` an artefact of
a module being zero: a field is its own maximal Cohen–Macaulay module, and the equality it
satisfies is `depth = dim = 0` with both sides computed.

Dimension zero is given its own constructor rather than being read off the regular case because a
Noetherian local ring of dimension zero need not be regular, while a regular local ring of
dimension zero is a field; the two constructors therefore cover different rings, and neither
subsumes the other.
-/

@[expose] public section

open IsLocalRing

/-- **A regular local ring is Cohen–Macaulay.** A minimal generating sequence of the maximal ideal
of a regular local ring is a regular sequence of length `dim R`, so `depth_𝔪(R) ≥ dim R`, while
`depth ≤ dim` always; hence `depth_𝔪(R) = dim R`. No bound on the dimension is involved, so this
provides Cohen–Macaulay rings of every dimension a regular local ring can have. -/
@[ega "0 17.1.3"]
public theorem IsRegularLocalRing.isCohenMacaulayLocalRing (R : Type*) [CommRing R]
    [IsRegularLocalRing R] : IsCohenMacaulayLocalRing R :=
  (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay R).mpr
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2

end
