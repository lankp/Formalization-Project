/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinFormalFibreAxioms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationAwayDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import Preliminaries.CommutativeAlgebra.EssFiniteType.TensorLocalization
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinFieldExtension
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
public import Preliminaries.MoreOnAlgebra.GRing.EssFiniteType
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# Gorenstein rings and Gorenstein local rings

## Main results

* `Dualizing.isGorensteinLocalRing_of_isGorensteinRing`: a Noetherian local ring all of whose
  localizations at primes are Gorenstein is a Gorenstein local ring.

## References

* [Stacks Project, Tag 0BJN](https://stacks.math.columbia.edu/tag/0BJN)
* [Stacks Project, Tag 0DW4](https://stacks.math.columbia.edu/tag/0DW4)
-/

@[expose] public section

open CategoryTheory IsLocalRing

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A Noetherian local ring which is a Gorenstein ring is a Gorenstein local ring. -/
theorem isGorensteinLocalRing_of_isGorensteinRing (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (h : IsGorensteinRing R) : IsGorensteinLocalRing R := by
  let e : R ≃ₐ[R] (Localization.AtPrime (maximalIdeal R)) :=
    IsLocalization.atUnits R (maximalIdeal R).primeCompl (fun x ↦ by simpa using! fun a ↦ a)
  exact isGorensteinLocalRing_of_ringEquiv e.toRingEquiv (h (maximalIdeal R))

end Dualizing
