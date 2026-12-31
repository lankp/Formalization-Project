/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FlatLocusFiniteModuleOpenness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FinitePresentationNearFlatPrime
public import SchemeTheory.MorphismsOfSchemes.Flat.StalkFinitePresentationAffine

/-!
# Openness of the flat locus of a finite module

Let $S$ be an $R$-algebra of finite presentation and let $M$ be a finite $S$-module. If $R$ has
finitely many weakly associated primes, then the set of the primes $q$ of $S$ with $M_q$ flat over
$R$ is open.

## Main results

* `DCAG.Flatness.isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes`

## References

* [Stacks Project, Tag 05IL](https://stacks.math.columbia.edu/tag/05IL)
-/

public section

universe u v w

namespace DCAG.Flatness

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  [Algebra.FinitePresentation R S] {M : Type w} [AddCommGroup M] [Module S M] [Module R M]
  [IsScalarTower R S M] [Module.Finite S M]

/-- Let `S` be an `R`-algebra of finite presentation and let `M` be a finite `S`-module. If `R` has
finitely many weakly associated primes, then the set of the primes `q` of `S` with `M_q` flat over
`R` is open. -/
@[stacks 05IL "openness of the relative flat locus"]
theorem isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes
    (hR : (weaklyAssociatedPrimes R R).Finite) :
    IsOpen {q : PrimeSpectrum S | Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)} := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨g, hgq, -, hflat⟩ := existsAwayFlatFinitePresentationOfFlatAtPrime R S M hR q hq
  refine ⟨PrimeSpectrum.basicOpen g, fun q' hq' => ?_, (PrimeSpectrum.basicOpen g).2, hgq⟩
  have : Module.Flat R (LocalizedModule.Away g M) := hflat
  exact Module.Flat.localizedModule_atPrime_of_away q'.asIdeal g
    ((PrimeSpectrum.mem_basicOpen g q').mp hq')

end DCAG.Flatness

end
