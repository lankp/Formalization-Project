/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/NormalDomain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.AsSubring
public import Preliminaries.CommutativeAlgebra.Serre.Defs

/-!
# A principal ideal of a normal domain is cut out at the height-one primes

Let `R` be a Noetherian normal domain and `a ∈ R` nonzero. An element of `R` which lies in `a R_𝔭`
for every prime `𝔭` of height one lies in `a R`. So a principal ideal is the intersection of
symbolic powers of the minimal primes over it.

The element `x / a` of the fraction field lies in `R_𝔭` for every `𝔭` of height one, and the
intersection of these rings is `R`
(`associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot`).

## Main results

* `Ideal.mem_span_singleton_of_forall_height_one`: an element of `R` that lies in `a R_𝔭` for every
  prime `𝔭` of height one lies in `a R`.

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
-/

@[expose] public section

universe u

namespace Ideal

/-- In a Noetherian normal domain, an element `x` which becomes divisible by a nonzero `a` in
every localization at a prime of height one is already divisible by `a`.

Divisibility in `R_𝔭` is written out as `∃ y s, s ∉ 𝔭 ∧ s * x = a * y`, which is what it comes
to in a domain. This is the content of item (1) of Stacks Tag 031T for the ideal `a R`, in the
form in which the affine step of Tag 0BD7 uses it. -/
theorem mem_span_singleton_of_forall_height_one
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {a x : R} (ha : a ≠ 0)
    (h : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ y s : R, s ∉ p ∧ s * x = a * y) :
    x ∈ Ideal.span {a} := by
  classical
  have hane : algebraMap R (FractionRing R) a ≠ 0 := by simpa using ha
  have hmem : algebraMap R (FractionRing R) x * (algebraMap R (FractionRing R) a)⁻¹ ∈
      (⨅ p : PrimeSpectrum R, ⨅ _ : p.asIdeal.height = 1,
        Localization.subalgebra.ofField (FractionRing R) _
          p.asIdeal.primeCompl_le_nonZeroDivisors) := by
    refine Algebra.mem_iInf.mpr fun p => Algebra.mem_iInf.mpr fun hp => ?_
    obtain ⟨y, s, hs, hsx⟩ := h p.asIdeal p.isPrime hp
    have hsne : algebraMap R (FractionRing R) s ≠ 0 := by
      simp [show s ≠ 0 from fun hc => hs (hc ▸ p.asIdeal.zero_mem)]
    refine ⟨y, s, hs, ?_⟩
    have hkey : algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) x =
        algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) y := by
      rw [← map_mul, ← map_mul, hsx]
    field_simp
    linear_combination hkey
  rw [(associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
    (FractionRing R)).2.1] at hmem
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
  refine Ideal.mem_span_singleton.mpr ⟨r, IsFractionRing.injective R (FractionRing R) ?_⟩
  rw [map_mul, hr]
  field_simp

end Ideal

end
