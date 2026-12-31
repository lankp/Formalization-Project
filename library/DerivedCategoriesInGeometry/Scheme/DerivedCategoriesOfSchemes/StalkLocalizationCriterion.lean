/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/StalkLocalizationCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DegreeZeroCohomology
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.MoreOnMorphisms.LocalRing

/-!
# Bijectivity and localization

A map of modules over a commutative ring is bijective if and only if its localization at every
prime is.

## Main results

* `DCAG.StalkLocalization.bijective_iff_forall_bijective_localizedMap`: this statement, see
  [Stacks, Tag 00HN].
* `DCAG.StalkLocalization.bijective_localizedModule_map_iff`: bijectivity of a localized map does
  not depend on the localizations.

## References

* [Stacks Project, Tag 00HN](https://stacks.math.columbia.edu/tag/00HN)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u w

namespace DCAG.StalkLocalization

/-- A map of modules is bijective if and only if its localization at every prime is ([Stacks, Tag
00HN]). -/
theorem bijective_iff_forall_bijective_localizedMap {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (F : M →ₗ[R] N) :
    Function.Bijective F ↔
      ∀ (p : Ideal R) [p.IsPrime],
        Function.Bijective (LocalizedModule.map p.primeCompl F) :=
  ⟨fun hF _ _ ↦ ⟨LocalizedModule.map_injective _ _ hF.1, LocalizedModule.map_surjective _ _ hF.2⟩,
    fun h ↦ bijective_of_localized_maximal F fun J hJ ↦ @h J hJ.isPrime⟩

/-- The localization of a map of modules at `S` is bijective for one choice of the localized
modules if and only if it is for another. -/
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
