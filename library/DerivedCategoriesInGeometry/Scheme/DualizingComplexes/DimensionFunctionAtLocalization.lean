/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DimensionFunctionAtLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# The dimension function at any localization

`Dualizing.dualizingDimension K p` is defined with `Localization.AtPrime p.asIdeal`.  Any other
localization of `A` at `p` gives the same value.

## Main results

* `Dualizing.isNormalizedDualizingComplex_extendScalars_iff_eq_dualizingDimension`: for a
  localization `R` of `A` at `p`, the shift `(R ⊗_A K)⟦-n⟧` is normalized if and only if
  `n = δ_K(p)`.

## References

* [Stacks Project, Tag 0A7W](https://stacks.math.columbia.edu/tag/0A7W)
* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
* [Stacks Project, Tag 0AWD](https://stacks.math.columbia.edu/tag/0AWD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.PseudoCoherence (derivedExtensionScalars)

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
/-- The case of a flat algebra `S → T` which is given by an isomorphism: extension of scalars from
`A` to `T` is that from `A` to `S`, up to it, so it keeps normalized shifts. -/
private theorem isNormalizedDualizingComplex_extendScalars_of_algEquiv
    {S T : Type u} [CommRing S] [CommRing T] [Algebra A S] [Algebra A T] [IsNoetherianRing S]
    [IsNoetherianRing T] [IsLocalRing S] [IsLocalRing T] (e : S ≃ₐ[A] T)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A S))]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A T))]
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ)
    (h : IsNormalizedDualizingComplex.{u, u}
      (((ModuleCat.extendScalars.{u, u, u} (algebraMap A S)).mapDerivedCategory.obj K)⟦m⟧)) :
    IsNormalizedDualizingComplex.{u, u}
      (((ModuleCat.extendScalars.{u, u, u} (algebraMap A T)).mapDerivedCategory.obj K)⟦m⟧) := by
  let : Algebra S T := (e : S →+* T).toAlgebra
  let : IsLocalization (Submonoid.powers (1 : S)) T :=
    IsLocalization.away_of_isUnit_of_bijective T isUnit_one e.bijective
  let : Module.Flat S T := IsLocalization.flat T (Submonoid.powers (1 : S))
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap S T)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr ‹_›)
  let : IsLocalHom (algebraMap S T) := IsLocalHom.of_surjective _ e.surjective
  have hmax : (IsLocalRing.maximalIdeal S).map (algebraMap S T) = IsLocalRing.maximalIdeal T :=
    IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv
  have hcomp : (algebraMap S T).comp (algebraMap A S) = algebraMap A T :=
    RingHom.ext fun x ↦ e.commutes x
  refine (isNormalizedDualizingComplex_congr.{u, u} ?_).mp
    (isNormalizedDualizingComplex_extendScalars_of_flat.{u, u, u} hmax _ h)
  exact ((ModuleCat.extendScalars.{u, u, u}
      (algebraMap S T)).mapDerivedCategory.commShiftIso m).app _ ≪≫
    (shiftFunctor (DerivedCategory (ModuleCat.{u} T)) m).mapIso
      ((extendScalarsCompMapDerivedCategoryIso (algebraMap A S) (algebraMap S T)
        (algebraMap A T) hcomp).app K)

/-- Let `K` be a dualizing complex over a Noetherian ring `A` and `R` a localization of `A` at a
prime `p`.  A shift `(R ⊗_A K)⟦-n⟧` is a normalized dualizing complex if and only if `n = δ_K(p)`.
-/
theorem isNormalizedDualizingComplex_extendScalars_iff_eq_dualizingDimension
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) (R : Type u) [CommRing R] [Algebra A R]
    [IsLocalization.AtPrime R p.asIdeal]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A R))]
    (n : ℤ) :
    letI : IsNoetherianRing R :=
      IsLocalization.isNoetherianRing p.asIdeal.primeCompl R inferInstance
    letI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p.asIdeal
    IsNormalizedDualizingComplex.{u, u}
        (((ModuleCat.extendScalars.{u, u, u} (algebraMap A R)).mapDerivedCategory.obj K)⟦-n⟧) ↔
      n = dualizingDimension.{u, u} K p := by
  let : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl R inferInstance
  let : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p.asIdeal
  let Ap := Localization.AtPrime p.asIdeal
  have : Module.Flat A Ap := IsLocalization.flat Ap p.asIdeal.primeCompl
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A Ap)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr ‹_›)
  refine isNormalizedDualizingComplex_shift_iff_eq.{u, u} _ (dualizingDimension.{u, u} K p) ?_ n
  refine isNormalizedDualizingComplex_extendScalars_of_algEquiv
    (IsLocalization.algEquiv p.asIdeal.primeCompl Ap R) K _ ?_
  exact (isNormalizedDualizingComplex_congr.{u, u}
    ((shiftFunctor (DerivedCategory (ModuleCat.{u} Ap)) _).mapIso
      ((derivedExtensionScalarsIsoExtendScalars (algebraMap A Ap)).app K))).mp
    (dualizingDimension_spec.{u, u} K hK p)

end Dualizing
