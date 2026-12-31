/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/RelativeAssassin/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# The relative assassin of a module over a ring map

## Main definitions

* `Module.relativeAssassin R S N`: the primes `𝔮` of `S` that are associated over `S` to
  `N ⊗[R] κ(𝔭)`, where `𝔭 = R ∩ 𝔮`.

## Implementation notes

An associated prime is here the annihilator of an element, not the radical of one as in Mathlib's
`associatedPrimes`. For `R = k` a field, `S = k[x₁, x₂, …]` and `N = S/(x₁², x₂², …)`, the prime
`(x₁, x₂, …)` is associated to `N` in Mathlib's sense only.

## References

* [StacksProject 05GC](https://stacks.math.columbia.edu/tag/05GC)

## Tags

associated prime, relative assassin, fibre module, fibre ring
-/

@[expose] public section

universe u v w

open TensorProduct

namespace Module

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
  (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- The *relative assassin* `Ass_{S/R}(N)`: the primes `𝔮` of `S` that are the annihilator of an
element of `N ⊗[R] κ(𝔭)`, where `𝔭 = R ∩ 𝔮`. -/
@[stacks 05GC]
def relativeAssassin : Set (PrimeSpectrum S) :=
  {q | ∃ m : N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField,
    (⊥ : Submodule S (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)).colon
      {m} = q.asIdeal}

variable {R S N}

/-- A prime `𝔮` of `S` lies in the relative assassin of `N` over `S/R` if and only if it is the
annihilator of some element of the fibre module `N ⊗_R κ(R ∩ 𝔮)`, that is, is an associated prime
over `S` of that module. -/
theorem mem_relativeAssassin_iff {q : PrimeSpectrum S} :
    q ∈ relativeAssassin R S N ↔
      ∃ m : N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField,
        (⊥ : Submodule S
          (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)).colon {m} =
          q.asIdeal := Iff.rfl

end Module
