/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularRing/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Localizations of regular rings

Mathlib's `IsRegularRing R` says that `R` is Noetherian and that `Localization.AtPrime p` is a
regular local ring for every prime `p`.

## Main results

* `IsRegularRing.isRegularLocalRing_of_isLocalization`: every localization of a regular ring at a
  prime is a regular local ring.
* `isRegularRing_of_isLocalization`: every localization of a regular ring is regular.

## References

* [Stacks Project, Tag 00OD](https://stacks.math.columbia.edu/tag/00OD)
-/

@[expose] public section

universe u v

/-- Every localization of a regular ring at a prime is a regular local ring. -/
@[stacks 00OD]
theorem IsRegularRing.isRegularLocalRing_of_isLocalization {R : Type u} [CommRing R]
    [IsRegularRing R] (p : Ideal R) [p.IsPrime] (S : Type v) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S p] : IsRegularLocalRing S :=
  IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) S).toRingEquiv

/-- Every localization of a regular ring is regular. -/
theorem isRegularRing_of_isLocalization {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [IsRegularRing R]
    (M : Submonoid R) [IsLocalization M S] : IsRegularRing S := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  rw [isRegularRing_iff]
  intro q hq
  have : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (T := Localization.AtPrime q) q
  exact IsRegularRing.isRegularLocalRing_of_isLocalization (q.comap (algebraMap R S))
    (Localization.AtPrime q)
