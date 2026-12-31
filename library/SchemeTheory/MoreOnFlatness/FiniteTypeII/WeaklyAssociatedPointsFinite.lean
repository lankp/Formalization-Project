/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteTypeII/WeaklyAssociatedPointsFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.Meromorphic.AffineSections

/-!
# Weakly associated points in an affine open subscheme

Let $F$ be a quasi-coherent module on a scheme $X$ and let $V$ be an affine open subscheme. The
weakly associated points of $F$ in $V$ are the weakly associated primes of $Γ(V, F)$.

## Main results

* `AlgebraicGeometry.weaklyAssociatedPoints_inter_eq_image_fromSpec`: the statement above
* `AlgebraicGeometry.weaklyAssociatedPrimes_sections_finite_iff`: $Γ(V, F)$ has finitely many weakly
  associated primes if and only if $F$ has finitely many weakly associated points in $V$

## References

* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The weakly associated points of a quasi-coherent module `F` in an affine open subscheme `V` are
the images of the weakly associated primes of `Γ(F, V)`. -/
theorem weaklyAssociatedPoints_inter_eq_image_fromSpec (F : X.Modules) [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) :
    DCAG.Divisors.weaklyAssociatedPoints F ∩ (V : Set X) =
      hV.fromSpec.base '' (PrimeSpectrum.asIdeal ⁻¹' weaklyAssociatedPrimes Γ(X, V) Γ(F, V)) := by
  ext x
  constructor
  · rintro ⟨hxF, hxV⟩
    exact ⟨hV.primeIdealOf ⟨x, hxV⟩,
      (isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F V hV x hxV).mpr hxF,
      hV.fromSpec_primeIdealOf ⟨x, hxV⟩⟩
  · rintro ⟨q, hq, rfl⟩
    have hxV : hV.fromSpec.base q ∈ V := hV.range_fromSpec.le ⟨q, rfl⟩
    have hq' : hV.primeIdealOf ⟨hV.fromSpec.base q, hxV⟩ = q :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf _)
    exact ⟨(isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F V hV _ hxV).mp (by rwa [hq']),
      hxV⟩

/-- Let `V` be an affine open subscheme. Then `Γ(F, V)` has finitely many weakly associated primes
if and only if `F` has finitely many weakly associated points in `V`. -/
theorem weaklyAssociatedPrimes_sections_finite_iff (F : X.Modules) [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) :
    (weaklyAssociatedPrimes Γ(X, V) Γ(F, V)).Finite ↔
      (DCAG.Divisors.weaklyAssociatedPoints F ∩ (V : Set X)).Finite := by
  rw [weaklyAssociatedPoints_inter_eq_image_fromSpec F hV]
  refine ⟨fun h => Set.Finite.image _ (h.preimage fun _ _ _ _ h => PrimeSpectrum.ext h),
    fun h => ?_⟩
  refine ((h.of_finite_image
    (hV.fromSpec.isOpenEmbedding.injective.injOn)).image PrimeSpectrum.asIdeal).subset ?_
  exact fun p hp => ⟨⟨p, hp.isPrime⟩, hp, rfl⟩

/-- If `F` has finitely many weakly associated points in `W`, then `Γ(F, V)` has finitely many
weakly associated primes for every affine open subscheme `V` of `W`. -/
theorem weaklyAssociatedPrimes_sections_finite (F : X.Modules) [F.IsQuasicoherent]
    {V W : X.Opens} (hV : IsAffineOpen V) (hVW : V ≤ W)
    (hW : (DCAG.Divisors.weaklyAssociatedPoints F ∩ (W : Set X)).Finite) :
    (weaklyAssociatedPrimes Γ(X, V) Γ(F, V)).Finite :=
  (weaklyAssociatedPrimes_sections_finite_iff F hV).mpr
    (hW.subset (Set.inter_subset_inter_right _ fun _ hx => hVW hx))

end AlgebraicGeometry
