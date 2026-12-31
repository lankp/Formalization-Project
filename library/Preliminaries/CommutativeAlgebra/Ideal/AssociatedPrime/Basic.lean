/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Associated primes and nonzerodivisors

## Main results

* `Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le`: let `M` be a module over a
  Noetherian ring with finitely many associated primes. An ideal contains a nonzerodivisor on `M` if
  and only if it is contained in no associated prime of `M`.

## References

* [Stacks Project, Tag 00LL](https://stacks.math.columbia.edu/tag/00LL)
* [Stacks Project, Tag 0587](https://stacks.math.columbia.edu/tag/0587)
* [Stacks Project, Tag 0GEC](https://stacks.math.columbia.edu/tag/0GEC)

## Tags

associated prime, nonzerodivisor, regular element, prime avoidance, Noetherian ring
-/

@[expose] public section

namespace DCAG.AssociatedPrimes.Avoidance

/-- An ideal contained in the union of the associated primes of `M`, of which there are finitely
many, is contained in one of them. -/
private lemma subset_biUnion_associatedPrimes_iff_exists_le {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommMonoid M] [Module R M] (hM : (associatedPrimes R M).Finite) :
    (I : Set R) ⊆ ⋃ 𝔮 ∈ associatedPrimes R M, (𝔮 : Set R) ↔
      ∃ 𝔮 ∈ associatedPrimes R M, I ≤ 𝔮 :=
  Ideal.subset_union_prime_finite hM ⊥ ⊥ fun _ h𝔮 _ _ ↦ h𝔮.isPrime

/-- Let `R` be a Noetherian ring, `M` an `R`-module with finitely many associated primes and
`I ⊆ R` an ideal. Then `I` contains an element that is a nonzerodivisor on `M` if and only if `I`
is contained in no associated prime of `M`. -/
@[stacks 00LL, sga "2 III 2.1" "(ii) <=> (iv)"]
theorem _root_.Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le {R : Type*}
    [CommRing R] [IsNoetherianRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (hM : (associatedPrimes R M).Finite) :
    (∃ x ∈ I, IsSMulRegular M x) ↔
      ∀ 𝔮 ∈ associatedPrimes R M, ¬ I ≤ 𝔮 := by
  rw [← not_iff_not]
  push Not
  rw [← subset_biUnion_associatedPrimes_iff_exists_le I M hM,
    biUnion_associatedPrimes_eq_compl_regular]
  rfl

end DCAG.AssociatedPrimes.Avoidance

add_to_stacks 0587 "the direction M = 0 implies Ass(M) = 0"
  associatedPrimes.eq_empty_of_subsingleton
add_to_stacks 0587 "the converse"
  associatedPrimes.nonempty
