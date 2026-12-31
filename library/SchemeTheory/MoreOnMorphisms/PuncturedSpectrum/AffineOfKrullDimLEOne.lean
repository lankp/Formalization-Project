/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PuncturedSpectrum/AffineOfKrullDimLEOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Zero
public import SchemeTheory.MoreOnMorphisms.PuncturedSpectrum.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The punctured spectrum of a Noetherian local ring of dimension one

Let `A` be a Noetherian local ring of Krull dimension at most one, but not zero. Then the punctured
spectrum of `A`, the open complement of the closed point of `Spec A`, is a basic open subset: prime
avoidance produces an element of the maximal ideal lying in no minimal prime, whose basic open set
is exactly the punctured spectrum. So the punctured spectrum is affine; the criterion is
`DCAG.Divisors.isAffineOpen_puncturedSpectrum_iff_krullDimLE_one`.

## Implementation notes

The dimension-one hypothesis enters only through `Ring.krullDimLE_one_iff`, which says that every
prime of `A` is either minimal or maximal. Prime avoidance is applied in the form
`Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite`, whose contrapositive supplies the required
element of the maximal ideal: the maximal ideal is not one of the finitely many minimal primes,
because a local ring whose maximal ideal is a minimal prime has dimension zero.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing

universe u

namespace DCAG.PuncturedSpectrum

/-- In a local ring of positive Krull dimension the maximal ideal is not a minimal prime: were it
minimal, every prime would be squeezed between it and itself, hence maximal. -/
private lemma maximalIdeal_notMem_minimalPrimes (A : Type u) [CommRing A] [IsLocalRing A]
    (h0 : ¬ Ring.KrullDimLE 0 A) : maximalIdeal A ∉ minimalPrimes A := by
  intro hmem
  refine h0 (Ring.krullDimLE_zero_iff.mpr fun I hI => ?_)
  have hle : I ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hI.ne_top
  rw [le_antisymm hle (((IsMinimalPrime.iff_minimal _).mp hmem).2 hI hle)]
  infer_instance

/-- Prime avoidance in a Noetherian local ring of positive Krull dimension: the maximal ideal
contains an element lying in none of the (finitely many) minimal primes. -/
private lemma exists_mem_maximalIdeal_notMem_minimalPrimes (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (h0 : ¬ Ring.KrullDimLE 0 A) :
    ∃ f ∈ maximalIdeal A, ∀ P ∈ minimalPrimes A, f ∉ P := by
  have hns : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ P ∈ minimalPrimes A, (P : Set A)) := by
    rw [Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite
      (minimalPrimes.finite_of_isNoetherianRing A) ⊥ ⊥
      (fun P hP _ _ => hP.isPrime) bot_ne_top bot_ne_top]
    exact maximalIdeal_notMem_minimalPrimes A h0
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hns
  exact ⟨f, hf, fun P hP hfP => hf' (Set.mem_biUnion hP hfP)⟩

/-- In a Noetherian local ring of Krull dimension at most one and positive Krull dimension, the
punctured spectrum is the basic open set of any element of the maximal ideal avoiding every
minimal prime: such an element lies in no non-maximal prime, since every prime is minimal or
maximal. -/
@[ega "IV 21.12.9" "special case"]
lemma exists_puncturedSpectrum_eq_basicOpen (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hA : Ring.KrullDimLE 1 A) (h0 : ¬ Ring.KrullDimLE 0 A) :
    ∃ f : ↑(CommRingCat.of A), puncturedSpectrum A = PrimeSpectrum.basicOpen f := by
  obtain ⟨f, hfm, hf⟩ := exists_mem_maximalIdeal_notMem_minimalPrimes A h0
  refine ⟨f, ?_⟩
  ext x
  change (x : PrimeSpectrum A) ≠ closedPoint A ↔ f ∉ (x : PrimeSpectrum A).asIdeal
  refine ⟨fun hx => ?_, fun hx hxc => hx ?_⟩
  · rcases Ring.krullDimLE_one_iff.mp hA (x : PrimeSpectrum A).asIdeal
      (x : PrimeSpectrum A).isPrime with hmin | hmax
    · exact hf _ hmin
    · exact absurd (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)) hx
  · exact (congrArg PrimeSpectrum.asIdeal hxc).symm ▸ hfm

end DCAG.PuncturedSpectrum

end
