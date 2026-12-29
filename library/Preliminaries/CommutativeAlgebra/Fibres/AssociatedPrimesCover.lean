/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Fibres/AssociatedPrimesCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Covering the associated primes of a module by standard opens

Let `R` be a ring, let `M` be an `R`-module and let `g : ι → R` be a family of elements. The
standard opens `D(g i)` cover the associated primes of `M` exactly when the canonical map
`M → ∏ i, M_{g i}` is injective. Over a Noetherian ring this is the only way the condition
`Ass(M) ⊆ ⋃ i, D(g i)` is ever used: it converts a statement about the associated primes of a
module into the injectivity of an explicit `R`-linear map, which is a condition that base
change can be made to preserve.

The companion fact is the one that makes it preserved. If an injective map of modules has a
flat cokernel, then every base change of it is still injective. Combining the two gives the
step that both Stacks 0573 and Stacks 05KP call "reversing the arguments above": having
arranged, by generic freeness (Stacks 051T), that the cokernel of `M → ∏ i, M` is flat over
the base, the covering condition on the associated primes spreads from the generic fibre to
every fibre.

## Main definitions

* `DCAG.Divisors.smulPi` is the `R`-linear map `M → (ι → M)` whose components are
  multiplication by the `g i`.

## Implementation notes

The localizations are not pinned to `LocalizedModule (Submonoid.powers (g i)) M`: the maps
`l i : M →ₗ[R] M' i` are arbitrary, constrained only by
`IsLocalizedModule (Submonoid.powers (g i)) (l i)`. The consumers of this criterion meet the
localizations as the sections `Γ(D(g i), F)` of a quasi-coherent sheaf, which are a model of
`M_{g i}` but not that model, so pinning it would force a transport at every use.

Two notions of associated prime are in play and both are used, each where it is cheapest.
Mathlib's `associatedPrimes R M` asks for a prime which is the *radical* of the annihilator of
an element; the strict notion `IsAssociatedPrimeStacks` of Stacks 00LA, which is the one the
Stacks project and `DCAG.Divisors.IsAssociatedPoint` use, asks for equality. The two agree
over a Noetherian ring (`isAssociatedPrime_iff`), and the statements below carry a Noetherian
hypothesis exactly where they need one: the direction producing an associated prime out of a
nonzero element does, the direction consuming one does not.

The covering condition is written `∀ p ∈ associatedPrimes R M, ∃ i, g i ∉ p` rather than as an
inclusion of subsets of `PrimeSpectrum R`, since `associatedPrimes` is a set of ideals; the
two readings agree because `g i ∉ p` is membership of the prime corresponding to `p` in the
standard open `D(g i)`.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 00HL](https://stacks.math.columbia.edu/tag/00HL)
* [Stacks Project, Tag 0565](https://stacks.math.columbia.edu/tag/0565)
* [Stacks Project, Tag 0573](https://stacks.math.columbia.edu/tag/0573)
* [Stacks Project, Tag 05KP](https://stacks.math.columbia.edu/tag/05KP)
-/

@[expose] public section

universe u

namespace DCAG.Divisors

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}

/-- A strict associated prime in the sense of Stacks 00LA is one in Mathlib's sense: the
annihilator of the witnessing element is the prime itself, so a fortiori has it as radical. -/
theorem mem_associatedPrimes_of_isAssociatedPrimeStacks {p : Ideal R}
    (h : IsAssociatedPrimeStacks R M p) : p ∈ associatedPrimes R M := by
  obtain ⟨hp, m, hm⟩ := h
  rw [Submodule.colon_span] at hm
  exact ⟨hp, m, hp.radical.symm.trans (congrArg Ideal.radical hm.symm)⟩

end DCAG.Divisors

end
