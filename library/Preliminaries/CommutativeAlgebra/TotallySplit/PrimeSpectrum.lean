/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/TotallySplit/PrimeSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.TotallySplit

/-!
# The spectrum of a totally split algebra

## Main results

* `Algebra.IsFiniteSplit.cardinalMk_primeSpectrum_eq_finrank`: the spectrum of a totally split
  algebra over a field has as many points as the algebra has dimensions.

## References

* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
-/

@[expose] public section

universe u v

namespace Algebra.IsFiniteSplit

/-- The spectrum of a totally split algebra over a field has exactly as many points as the
dimension of the algebra. -/
theorem cardinalMk_primeSpectrum_eq_finrank {K : Type u} {A : Type v} [Field K]
    [CommRing A] [Algebra K A] [Algebra.IsFiniteSplit K A] :
    Cardinal.mk (PrimeSpectrum A) = Module.finrank K A := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K A
  have hrank : Module.finrank K A = n := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi]
    simp
  have epts : PrimeSpectrum A ≃ Fin n :=
    (PrimeSpectrum.comapEquiv e.toRingEquiv).toEquiv.trans <|
      (PrimeSpectrum.sigmaToPiHomeo (fun _ : Fin n ↦ K)).toEquiv.symm.trans <|
        (Equiv.sigmaEquivProd (Fin n) (PrimeSpectrum K)).trans <|
          Equiv.prodUnique (Fin n) (PrimeSpectrum K)
  rw [hrank, Cardinal.mk_eq_nat_iff]
  exact ⟨epts⟩

end Algebra.IsFiniteSplit
