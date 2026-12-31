/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/HeightOneDVR.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import SchemeTheory.Divisors.InvertiblePullbackFlat.NormalDomain
import Preliminaries.Tags.StacksAttribute

/-!
# The discrete valuation rings at the height-one primes over a principal ideal

Let `R` be a Noetherian domain and `f ∈ R` nonzero. The primes of height one that contain `f` are
the minimal primes over `(f)`. If `R` is normal, its localization at a prime of height one is a
discrete valuation ring: it is a Noetherian local normal domain of dimension one.

## Main results

* `Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton`: a prime minimal over a nonzero
  principal ideal of a Noetherian domain has height one.
* `isDiscreteValuationRing_localizationAtPrime_of_height_eq_one`: the localization of a Noetherian
  normal domain at a prime of height one is a discrete valuation ring.
* `Ideal.mem_minimalPrimes_span_singleton_of_height_eq_one`: a prime of height one that contains
  `f ≠ 0` is minimal over `(f)`.

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
* [Stacks Project, Tag 00KV](https://stacks.math.columbia.edu/tag/00KV)
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)
-/

@[expose] public section

universe u

open IsLocalRing

namespace Ideal

/-- A prime minimal over a nonzero principal ideal of a Noetherian domain has height one: at most
one by Krull's principal ideal theorem, and at least one because it is nonzero. See also
[Stacks, Tag 00KV]. -/
@[ega "0 16.3.2" "special case", ega "IV 5.2.5" "more general"]
theorem height_eq_one_of_mem_minimalPrimes_span_singleton
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0)
    {p : Ideal R} (hp : p ∈ (Ideal.span {f}).minimalPrimes) : p.height = 1 := by
  have hprime : p.IsPrime := hp.isPrime
  refine le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) p hp) ?_
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  intro hbot
  exact hf (by simpa [hbot] using hp.1.2 (Ideal.mem_span_singleton_self f))

end Ideal

/-- The localization of a Noetherian normal domain at a prime of height one is a discrete
valuation ring. The localization is again Noetherian, local, a domain and integrally closed, and
its Krull dimension is the height of the prime, so item (5) of Stacks Tag 00PD applies. -/
theorem isDiscreteValuationRing_localizationAtPrime_of_height_eq_one
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hic : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
      p.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim (Localization.AtPrime p) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hp,
      WithBot.coe_one]
  have hpack : IsNoetherianRing (Localization.AtPrime p) ∧ IsLocalRing (Localization.AtPrime p) ∧
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, hic, hdim⟩
  obtain ⟨_, hdvr⟩ := ((isDiscreteValuationRing_tfae (Localization.AtPrime p)).out 5 1).mp hpack
  exact hdvr

section SymbolicPowers

namespace Ideal

/-- A prime of height one containing a nonzero element `f` of a Noetherian domain is one of the
minimal primes over `(f)`: it contains such a minimal prime, which already has height one, so the
two coincide. -/
theorem mem_minimalPrimes_span_singleton_of_height_eq_one
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0)
    {p : Ideal R} [p.IsPrime] (hfp : f ∈ p) (hp : p.height = 1) :
    p ∈ (Ideal.span {f}).minimalPrimes := by
  obtain ⟨q, hq, hqp⟩ :=
    Ideal.exists_minimalPrimes_le (I := Ideal.span {f}) (J := p)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfp))
  have := hq.isPrime
  have hq1 : q.height = 1 := Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton hf hq
  have : q.FiniteHeight := q.finiteHeight_iff.mpr (Or.inr (by simp [hq1]))
  have hqe : q = p := Ideal.eq_of_le_of_height_le q hqp (by rw [hp, hq1])
  exact hqe ▸ hq

end Ideal

end SymbolicPowers

end
