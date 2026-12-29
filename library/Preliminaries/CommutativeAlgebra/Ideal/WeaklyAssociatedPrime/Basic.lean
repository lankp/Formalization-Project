/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Modules without weakly associated primes

## Main results

* `weakAss_empty_iff_zero`: a module is zero if and only if it has no weakly associated primes.

## References

* [Stacks Project, Tag 0588](https://stacks.math.columbia.edu/tag/0588)
-/

@[expose] public section

/-- Stacks Tag 0588 (Lemma 10.66.5): an `R`-module `M` is the zero module if and
only if it has no weakly associated primes. -/
@[stacks 0588]
theorem weakAss_empty_iff_zero {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] :
    (∀ m : M, m = 0) ↔ weaklyAssociatedPrimes R M = ∅ := by
  refine ⟨fun hM ↦ Set.eq_empty_of_forall_notMem fun I ⟨m, hm⟩ ↦ ?_, fun hW m ↦ ?_⟩
  · exact hm.1.1.ne_top <| top_le_iff.mp <| by
      simpa [hM m, Submodule.annihilator_bot] using hm.1.2
  · by_contra hm0
    obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (I := (R ∙ m).annihilator)
      (by simpa [Submodule.annihilator_eq_top_iff])
    exact Set.eq_empty_iff_forall_notMem.mp hW p ⟨m, hp⟩

-- ===== merged from DCAG.Ch10.Sec66.Tag05C6 =====

@[expose] public section
