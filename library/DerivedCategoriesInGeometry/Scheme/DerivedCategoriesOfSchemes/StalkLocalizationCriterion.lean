/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/StalkLocalizationCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DegreeZeroCohomology
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.Schemes.QcohLimits.Sections

/-!
# Invertibility over an affine open is detected by the stalks

Let `X` be a scheme, `U ⊆ X` an affine open and `A = Γ(X, U)`. For a quasi-coherent
`𝒪_X`-module `F` the germ map `Γ(F, U) → F_x` at a point `x ∈ U` exhibits the stalk as the
localization of `Γ(F, U)` at the prime of `x`, and every prime of `A` arises this way. Localized
at a prime, the germ map carries the map on sections of a morphism `ψ : F ⟶ G` to the map on
stalks; since a map of modules is bijective exactly when all of its localizations are, the map
`Γ(F, U) → Γ(G, U)` is bijective exactly when `ψ` is an isomorphism on every stalk at a point
of `U`.

The same statement in the derived category reads: for `K, L ∈ D(𝒪_X)` whose degree-`n`
cohomology sheaves are quasi-coherent and `φ : K ⟶ L`, the map `Γ(U, Hⁿ(φ))` is bijective
exactly when `Hⁿ` of the derived stalk of `φ` is invertible at every point of `U`. On an affine
scheme the left-hand side is `Hⁿ(RΓ(Spec R, φ))`, the cohomology of derived global sections
being the global sections of cohomology for complexes with quasi-coherent cohomology; so
invertibility of `Hⁿ(RΓ(Spec R, φ))` is a pointwise condition on derived stalks.

## Main results

All names are in the namespace `DCAG.StalkLocalization`.

* `bijective_iff_forall_bijective_localizedMap`: a map of modules is bijective exactly when all
  of its localizations at primes are. This is the local criterion of [Stacks, Tag 00HN] (6).

## Implementation notes

The germ map and its localization property are
`DCAG.AlgebraicGeometry.AssociatedPointPrime.germₗ` and `isLocalizedModule_germₗ`; the map on
sections is `DCAG.AlgebraicGeometry.QcohLimits.appₗ`. The two scalar actions on a stalk — over
`𝒪_{X,x}` and over `Γ(X, U)` through the germ map — agree by definition, which is what lets the
map on stalks be read as a `Γ(X, U)`-linear map.

The model of the derived category is a binder, `[HasDerivedCategory.{w} ·]`, for the sheaves of
modules and for every stalk ring.

## References

* [Stacks Project, Tag 00HN](https://stacks.math.columbia.edu/tag/00HN)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.AssociatedPointPrime
open DCAG.AlgebraicGeometry.QcohLimits

universe u w

namespace DCAG.StalkLocalization

/-! ### The local criterion -/

/-- **A map of modules is bijective exactly when all of its localizations are.** This is the
local criterion of [Stacks, Tag 00HN] (6), stated at all primes. -/
theorem bijective_iff_forall_bijective_localizedMap {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (F : M →ₗ[R] N) :
    Function.Bijective F ↔
      ∀ (p : Ideal R) [p.IsPrime],
        Function.Bijective (LocalizedModule.map p.primeCompl F) :=
  ⟨fun hF _ _ => ⟨LocalizedModule.map_injective _ _ hF.1, LocalizedModule.map_surjective _ _ hF.2⟩,
    fun h => bijective_of_localized_maximal F fun J hJ => @h J hJ.isPrime⟩

/-- **Any two localizations of a map agree on bijectivity.** The localization of `F` at `S`
computed in `LocalizedModule` is bijective exactly when the one computed through arbitrary
localization maps `g₁, g₂` is. -/
theorem bijective_localizedModule_map_iff {R : Type u} [CommRing R]
    {M N M' N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (S : Submonoid R) (F : M →ₗ[R] N) (g₁ : M →ₗ[R] M') (g₂ : N →ₗ[R] N')
    [IsLocalizedModule S g₁] [IsLocalizedModule S g₂] :
    Function.Bijective (LocalizedModule.map S F) ↔
      Function.Bijective (IsLocalizedModule.map S g₁ g₂ F) := by
  rw [LocalizedModule.coe_map_eq g₁ g₂ F, EquivLike.comp_bijective, EquivLike.bijective_comp]

end DCAG.StalkLocalization

end
