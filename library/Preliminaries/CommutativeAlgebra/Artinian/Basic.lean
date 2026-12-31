/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Artinian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Artinian rings

## Main results

* `MaximalSpectrum.algebraMap_pi_bijective`: a commutative semiring with discrete prime spectrum is
  the product of its localizations at its maximal ideals.

## References

* [Stacks Project, Tag 00J6](https://stacks.math.columbia.edu/tag/00J6)
* [Stacks Project, Tag 00JA](https://stacks.math.columbia.edu/tag/00JA)
* [Stacks Project, Tag 00JB](https://stacks.math.columbia.edu/tag/00JB)
-/

@[expose] public section

namespace MaximalSpectrum

/-- A commutative semiring with discrete prime spectrum, for example an Artinian ring, is the
product of its localizations at its maximal ideals. -/
@[stacks 00JA "the product decomposition",
  stacks 00JB,
  sga "3 VIIB 0.1.1" "partial"]
theorem algebraMap_pi_bijective (R : Type*) [CommSemiring R]
    [DiscreteTopology (PrimeSpectrum R)]
    (Rₘ : MaximalSpectrum R → Type*) [∀ m, CommSemiring (Rₘ m)] [∀ m, Algebra R (Rₘ m)]
    [∀ m, IsLocalization.AtPrime (Rₘ m) m.asIdeal] :
    Function.Bijective (algebraMap R (∀ m, Rₘ m)) :=
  bijective_algebraMap_of_linearEquiv <| ((toPiLocalizationEquiv R).trans <|
    AlgEquiv.piCongrRight fun m ↦ Localization.algEquiv m.asIdeal.primeCompl (Rₘ m)).toLinearEquiv

end MaximalSpectrum

add_to_stacks 00J6 IsArtinianRing.of_finite

add_to_stacks 00J5 monotone_stabilizes_iff_artinian
