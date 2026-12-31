/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DimensionFunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedFiniteMap
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift

/-!
# The dimension function of a dualizing complex

Let `K` be a dualizing complex over a Noetherian ring `A` and `p` a prime.  Exactly one shift
`K_p⟦-n⟧` of the localization is a normalized dualizing complex over `A_p`; the integer `n` is the
value at `p` of the dimension function `δ_K`.

## Main definitions

* `Dualizing.dualizingDimension`: the dimension function.

## Main results

* `Dualizing.dualizingDimension_eq_iff`: `K_p⟦-n⟧` is normalized if and only if `n = δ_K(p)`.

## References

* [Stacks Project, Tag 0A7W](https://stacks.math.columbia.edu/tag/0A7W)
* [Stacks Project, Tag 0A7N](https://stacks.math.columbia.edu/tag/0A7N)
* [Stacks Project, Tag 0A7L](https://stacks.math.columbia.edu/tag/0A7L)
* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Exactly one shift of a dualizing complex over a Noetherian local ring is normalized. -/
private theorem exists_isNormalizedDualizingComplex_shift_set_eq_singleton
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (L : DerivedCategory (ModuleCat.{max v u} R)) (hL : IsDualizingComplex L) :
    ∃ m : ℤ, IsNormalizedDualizingComplex.{u, v} (L⟦-m⟧) ∧
      {n : ℤ | IsNormalizedDualizingComplex.{u, v} (L⟦-n⟧)} = {m} := by
  obtain ⟨m, hm⟩ := exists_isNormalizedDualizingComplex_shift.{u, v} L hL
  refine ⟨m, hm, ?_⟩
  ext n
  change IsNormalizedDualizingComplex.{u, v} (L⟦-n⟧) ↔ n = m
  exact isNormalizedDualizingComplex_shift_iff_eq.{u, v} L m hm n

/-- The normalizing shift of a dualizing complex over a Noetherian local ring is the infimum of the
normalizing shifts. -/
private theorem isNormalizedDualizingComplex_shift_iff_eq_sInf
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (L : DerivedCategory (ModuleCat.{max v u} R)) (hL : IsDualizingComplex L) (n : ℤ) :
    IsNormalizedDualizingComplex.{u, v} (L⟦-n⟧) ↔
      n = sInf {k : ℤ | IsNormalizedDualizingComplex.{u, v} (L⟦-k⟧)} := by
  obtain ⟨m, hm, hset⟩ := exists_isNormalizedDualizingComplex_shift_set_eq_singleton.{u, v} L hL
  rw [hset, csInf_singleton]
  exact isNormalizedDualizingComplex_shift_iff_eq.{u, v} L m hm n

/-- **The dimension function** of a dualizing complex `K` over a Noetherian ring `A`: its value at
a prime `p` is the integer `n` for which `K_p⟦-n⟧` is a normalized dualizing complex over `A_p`.
This integer is unique, `Dualizing.dualizingDimension_eq_iff`; the infimum names it without a
choice. -/
@[stacks 0A7W "the function δ attached to a dualizing complex over a Noetherian ring"]
noncomputable def dualizingDimension {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (p : PrimeSpectrum A) : ℤ :=
  sInf {n : ℤ | IsNormalizedDualizingComplex.{u, v}
    (((DCAG.PseudoCoherence.derivedExtensionScalars
      (algebraMap A (Localization.AtPrime p.asIdeal))).obj K)⟦-n⟧)}

/-- The localization of a dualizing complex at a prime is a dualizing complex ([Stacks, Tag 0A7G]).
-/
theorem isDualizingComplex_localizationAtPrime {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) :
    IsDualizingComplex
      ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap A (Localization.AtPrime p.asIdeal))).obj K) :=
  isDualizingComplex_localization p.asIdeal.primeCompl K hK

/-- The shift `K_p⟦-n⟧` of the localization of a dualizing complex is normalized if and only if `n
= δ_K(p)`. -/
@[stacks 0A7W "δ(p) is the unique integer n with K_p⟦-n⟧ normalized over A_p"]
theorem dualizingDimension_eq_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) (n : ℤ) :
    IsNormalizedDualizingComplex.{u, v}
        (((DCAG.PseudoCoherence.derivedExtensionScalars
          (algebraMap A (Localization.AtPrime p.asIdeal))).obj K)⟦-n⟧) ↔
      n = dualizingDimension.{u, v} K p :=
  isNormalizedDualizingComplex_shift_iff_eq_sInf.{u, v} _
    (isDualizingComplex_localizationAtPrime.{u, v} K hK p) n

/-- The shift `K_p⟦-δ_K(p)⟧` of the localization of a dualizing complex is normalized. -/
theorem dualizingDimension_spec {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) :
    IsNormalizedDualizingComplex.{u, v}
      (((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap A (Localization.AtPrime p.asIdeal))).obj K)⟦
          -dualizingDimension.{u, v} K p⟧) :=
  (dualizingDimension_eq_iff.{u, v} K hK p _).mpr rfl

end Dualizing
