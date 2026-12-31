/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension

/-!
# Regularity of the local rings of a polynomial ring

The local rings of a polynomial ring in finitely many variables are regular where the base ring is.

## Main results

* `MvPolynomial.isRegularLocalRing_localization_atPrime`: a polynomial ring in finitely many
  variables is regular at every prime over a prime at which the base ring is regular.
-/

public section

open MvPolynomial

namespace MvPolynomial

attribute [local instance] algebraMvPolynomial

variable {R : Type*} [CommRing R]

/-- Let `Q` be a prime ideal of a polynomial ring over `R` in finitely many variables such that `R`
is regular at the prime below `Q`. Then the polynomial ring is regular at `Q` -/
theorem isRegularLocalRing_localization_atPrime {σ : Type*} [Finite σ]
    (Q : Ideal (MvPolynomial σ R)) [Q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (Q.comap (C : R →+* MvPolynomial σ R)))] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let p := Q.comap (C : R →+* MvPolynomial σ R)
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ (Localization.AtPrime p)) :=
    algebraMvPolynomial
  have hT : IsLocalization (p.primeCompl.map (C : R →+* MvPolynomial σ R))
      (MvPolynomial σ (Localization.AtPrime p)) :=
    inferInstance
  have hdisj : Disjoint ((p.primeCompl.map (C : R →+* MvPolynomial σ R) :
      Submonoid _) : Set (MvPolynomial σ R)) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ h
    exact hr h
  let Q' := Q.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ (Localization.AtPrime p)))
  have hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _
    (MvPolynomial σ (Localization.AtPrime p)) Q ‹_› hdisj
  have hc : Q'.comap
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ (Localization.AtPrime p))) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint _ (MvPolynomial σ (Localization.AtPrime p))
      ‹_› hdisj
  have : IsRegularRing (Localization.AtPrime p) :=
    ((IsLocalRing.isRegularRing_tfae (R := Localization.AtPrime p)).out 1 3).1 ‹_›
  have : IsRegularRing (MvPolynomial σ (Localization.AtPrime p)) :=
    inferInstance
  have h : IsLocalization.AtPrime (Localization.AtPrime Q') Q := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (p.primeCompl.map (C : R →+* MvPolynomial σ R)) (Localization.AtPrime Q') Q'
    simpa only [hc] using this
  exact .of_ringEquiv (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q')
    (Localization.AtPrime Q)).toRingEquiv
end MvPolynomial
