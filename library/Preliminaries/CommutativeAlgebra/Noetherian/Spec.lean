/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Noetherian/Spec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Noetherian rings and their spectra

A finite type base change of a Noetherian ring is Noetherian. The other results on Noetherian
spectra are in Mathlib and receive their tags here.

## References

* [Stacks Project, Tag 0CY6](https://stacks.math.columbia.edu/tag/0CY6)
-/

@[expose] public section

add_to_stacks 00FN "(1)" Algebra.FiniteType.isNoetherianRing
add_to_sga "3 VIB 10.10" "more general" Algebra.FiniteType.isNoetherianRing
add_to_sga "5 V 5.1.4" "special case" Algebra.FiniteType.isNoetherianRing
add_to_ega "0 22.3.1" "Noetherianity of A" Algebra.FiniteType.isNoetherianRing
add_to_ega "0 23.2.5" "Noetherian clause" Algebra.FiniteType.isNoetherianRing
add_to_ega "II 2.1.5" "sufficiency" Algebra.FiniteType.isNoetherianRing
add_to_ega "IV 1.4.1" "more general" Algebra.FiniteType.isNoetherianRing
add_to_ega "IV 1.5.3" "affine case" Algebra.FiniteType.isNoetherianRing

add_to_stacks 00FN "(2)" IsLocalization.isNoetherianRing
add_to_ega "0 10.3.1.1" "B is Noetherian" IsLocalization.isNoetherianRing

add_to_stacks 00FQ PrimeSpectrum.instNoetherianSpace
add_to_ega "I 1.1.6" PrimeSpectrum.instNoetherianSpace

add_to_stacks 00FR minimalPrimes.finite_of_isNoetherianRing
add_to_ega "0 1.1.1" "Minimal primes over (0)" minimalPrimes.finite_of_isNoetherianRing
add_to_ega "0 2.2.5" "affine, ring-theoretic"
  minimalPrimes.finite_of_isNoetherianRing

/-- Let `R'` be an `R`-algebra of finite type and `S` a Noetherian `R`-algebra. Then `R' ⊗[R] S` is
Noetherian. -/
@[stacks 0CY6,
  ega "I 6.3.8" "affine case",
  ega "IV 1.5.5" "affine case",
  ega "I 10.13.5" "(ii)",
  ega "I 6.6.7" "affine case",
  ega "II 2.1.5" "sufficiency",
  ega "IV 1.3.5" "affine schemes",
  ega "IV 6.7.1.1" "special case",
  sga "1 III 1.4" "partial",
  sga "5 V 5.1.4" "special case",
  sga "5 V 5.1.5" "special case",
  sga "6 X 7.15" "special case",
  sga "6 X 7.17" "special case"]
theorem isNoetherianRing_tensorProduct_of_finiteType
    (R R' S : Type*) [CommRing R] [CommRing R'] [CommRing S]
    [Algebra R R'] [Algebra R S]
    [Algebra.FiniteType R R'] [IsNoetherianRing S] :
    IsNoetherianRing (TensorProduct R R' S) :=
  have : Algebra.FiniteType S (TensorProduct R S R') := Algebra.FiniteType.baseChange S
  have : IsNoetherianRing (TensorProduct R S R') := Algebra.FiniteType.isNoetherianRing S _
  isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R S R').toRingEquiv

add_to_ega "0 2.2.5" "affine case" TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
