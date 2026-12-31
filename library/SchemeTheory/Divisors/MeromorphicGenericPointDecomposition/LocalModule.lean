/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/LocalModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.PiOfSubmonoids
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Local

/-!
# Localization of a module at the minimal primes

## Main results

* `isLocalizedModule_pi_of_bijOn_minimalPrimes`: let `A` be a commutative ring with finitely many
  minimal primes, whose zerodivisors lie in minimal primes. The product of the localizations of an
  `A`-module at the minimal primes is its localization at the nonzerodivisors.

## References

* [Stacks Project, Tag 02LX](https://stacks.math.columbia.edu/tag/02LX)
* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
-/

@[expose] public section

universe u v w

variable {A : Type u} [CommRing A] {ι : Type v}
  {B : ι → Type w} [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
  {M : Type*} [AddCommGroup M] [Module A M]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
  [∀ i, Module (B i) (N i)] [∀ i, IsScalarTower A (B i) (N i)]

/-- Let `A` be a commutative ring whose zerodivisors lie in minimal primes, let `q` enumerate its
minimal primes without repetition, finite in number, and let `M` be an `A`-module. Then the product
of localizations of `M` at the `q i` is the localization of `M` at the nonzerodivisors of `A`
([Stacks, Tag 02LX]). -/
theorem isLocalizedModule_pi_of_bijOn_minimalPrimes
    (hzd : ∀ x : A, x ∉ nonZeroDivisors A → ∃ p ∈ minimalPrimes A, x ∈ p)
    [Finite ι] (q : ι → Ideal A) [∀ i, (q i).IsPrime]
    (hmem : ∀ i, q i ∈ minimalPrimes A) (hinj : Function.Injective q)
    (hsurj : ∀ p ∈ minimalPrimes A, ∃ i, q i = p)
    [∀ i, IsLocalization (q i).primeCompl (B i)]
    (f : ∀ i, M →ₗ[A] N i) [∀ i, IsLocalizedModule (q i).primeCompl (f i)] :
    IsLocalizedModule (nonZeroDivisors A) (LinearMap.pi f) :=
  isLocalizedModule_pi_of_isLocalization_pi (B := B) _ (fun i ↦ (q i).primeCompl)
    (isLocalization_pi_of_bijOn_minimalPrimes hzd q hmem hinj hsurj B) f
