/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Catenary/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Tags.StacksAttribute
import SchemeTheory.PropertiesOfSchemes.SchemeTypesAndCatenary.Catenary

/-!
# Comparing the catenary predicates, and localization

This repository carries two formulations of catenarity for a commutative ring. `Ring.IsCatenary`
asks, for each pair of primes `p ≤ q`, that the chains of primes from `p` to `q` be of bounded
length and that the saturated ones all have one common length. `IsUniversallyCatenary` is phrased
instead through the topological predicate `IrreducibleClosedsCodim.IsCatenarySpace`, which asks
that for each pair of irreducible closed subsets `Y ⊆ Y'` the codimension `topCodim Y Y'` be
finite and that every maximal chain realize it.

The two agree, and this module proves it. The comparison runs through
`Catenary.IsCatenaryOrder`, the order-theoretic form of the condition: a bound on the lengths of
chains plus equality of the lengths of saturated chains. Over `IrreducibleCloseds X` the bound is
exactly finiteness of `topCodim`, and the common saturated length is then forced to equal it.

The payoff is that localization-stability, already available for the topological predicate, holds
for `Ring.IsUniversallyCatenary` as well.

## References

* [Stacks Project, Tag 00NI](https://stacks.math.columbia.edu/tag/00NI)
* [Stacks Project, Tag 00NJ](https://stacks.math.columbia.edu/tag/00NJ)
* [Stacks Project, Tag 00NL](https://stacks.math.columbia.edu/tag/00NL)
* [Stacks Project, Tag 02I1](https://stacks.math.columbia.edu/tag/02I1)
* [Stacks Project, Tag 02IH](https://stacks.math.columbia.edu/tag/02IH)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace Ring

/-- A catenary ring has catenary poset of primes: the two conditions differ only in that
`Ring.IsCatenary` presents a saturated chain as an `LTSeries` all of whose steps cover, and
`Catenary.IsCatenaryOrder` presents it as a `RelSeries` for `⋖`. -/
theorem IsCatenary.isCatenaryOrder {R : Type u} [CommRing R] (hR : IsCatenary R) :
    Catenary.IsCatenaryOrder (PrimeSpectrum R) := by
  intro p q hpq
  obtain ⟨hbound, n, hn⟩ := hR p q hpq
  refine ⟨hbound, ?_⟩
  intro s t hs ht hs' ht'
  let s' : LTSeries (PrimeSpectrum R) := ⟨s.length, s.toFun, fun i => (s.step i).lt⟩
  let t' : LTSeries (PrimeSpectrum R) := ⟨t.length, t.toFun, fun i => (t.step i).lt⟩
  exact (hn s' hs ht s.step).trans (hn t' hs' ht' t.step).symm

end Ring
