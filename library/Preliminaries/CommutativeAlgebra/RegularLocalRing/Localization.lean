/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension

/-!
# Localizations of regular local rings

A localization of a regular local ring at a prime is a regular local ring (Stacks 0AFS).

## Main results

* `IsLocalization.AtPrime.isRegularLocalRing`: a localization of a regular local ring at a prime
  is a regular local ring.

## References

* [Stacks Project, Tag 0AFS](https://stacks.math.columbia.edu/tag/0AFS)
-/

public section

universe u

namespace IsLocalization.AtPrime

/-- A localization of a regular local ring at a prime is a regular local ring a regular local ring
is a regular ring (AxiomMath's `IsLocalRing.isRegularRing_tfae`), whose localizations at primes are
regular local rings by definition. -/
theorem isRegularLocalRing {R T : Type u} [CommRing R] [CommRing T] [hR : IsRegularLocalRing R]
    [Algebra R T] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime T p] :
    IsRegularLocalRing T := by
  have hreg : IsRegularRing R := (IsLocalRing.isRegularRing_tfae (R := R)).out 1 3 |>.mp hR
  exact .of_ringEquiv (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) T).toRingEquiv

end IsLocalization.AtPrime
