/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein

/-!
# Localizations of Gorenstein rings

A localization of a Gorenstein ring is Gorenstein, and so is a ring isomorphic to a Gorenstein ring.

## Main results

* `Dualizing.isGorensteinRing_of_isLocalization`: the statement for localizations.
* `Dualizing.isGorensteinRing_of_ringEquiv`: the statement for isomorphisms.

## Implementation notes

That the second ring is Noetherian follows; it is a `letI` in the statements, since
`IsGorensteinRing` needs it.

## References

* [Stacks Project, Tag 0DW7](https://stacks.math.columbia.edu/tag/0DW7)
* [Stacks Project, Tag 0BJL](https://stacks.math.columbia.edu/tag/0BJL)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A localization of a Gorenstein ring is Gorenstein. -/
theorem isGorensteinRing_of_isLocalization {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hR : IsGorensteinRing R) (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] :
    letI : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
    IsGorensteinRing S := by
  let : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  intro q hq
  let : q.IsPrime := hq
  let : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ q
  exact isGorensteinLocalRing_of_ringEquiv
    (IsLocalization.algEquiv (q.comap (algebraMap R S)).primeCompl
      (Localization.AtPrime (q.comap (algebraMap R S)))
      (Localization.AtPrime q)).symm.toRingEquiv
    (hR (q.comap (algebraMap R S)))

/-- A ring isomorphic to a Gorenstein ring is Gorenstein. -/
theorem isGorensteinRing_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] (e : R ≃+* S) (hR : IsGorensteinRing R) :
    letI : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
    IsGorensteinRing S := by
  let : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  intro q hq
  let : q.IsPrime := hq
  exact isGorensteinLocalRing_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap e))
      (Localization.AtPrime q) e (e.map_primeCompl_comap_eq q)).symm
    (hR (q.comap e))

end Dualizing

end
