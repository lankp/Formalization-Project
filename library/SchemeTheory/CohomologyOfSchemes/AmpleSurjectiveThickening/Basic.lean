/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleSurjectiveThickening/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.StalkBridge.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Nilpotent
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.IntersectionGeneration

/-!
# Ampleness along a surjective closed immersion

Let `i : Z ⟶ X` be a surjective closed immersion onto a locally Noetherian scheme and `L` an
invertible module on `X`.  If `i^* L` is ample and its sections lift to `X` up to powers, then `L`
is ample.

## Main definitions

* `DCAG.AmpleSurjectiveThickening.SectionsLiftAfterPower`: the sections of the powers of `i^* L`
  with affine nonvanishing locus lift, up to powers.

## Main results

* `DCAG.AmpleSurjectiveThickening.isAffine_of_surjective_isClosedImmersion`: the target of a
  surjective closed immersion from an affine scheme is affine, if it is locally Noetherian.
* `DCAG.AmpleSurjectiveThickening.isAmple_of_isAmple_modulePullback`: `L` is ample.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YQ, 09MS

## Tags

ample invertible module, closed immersion, thickening
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory

universe u

namespace DCAG.AmpleSurjectiveThickening

/-- The target of a surjective morphism from a quasi-compact scheme is quasi-compact. -/
theorem compactSpace_of_surjective {A B : Scheme.{u}} (j : A ⟶ B) [Surjective j]
    [CompactSpace A] : CompactSpace B := by
  rw [← isCompact_univ_iff, ← j.surjective.range_eq]
  exact isCompact_range j.continuous

/-- A locally Noetherian scheme is affine if it is the target of a surjective closed immersion from
an affine scheme.  This is Chevalley's criterion for a finite surjective morphism. -/
theorem isAffine_of_surjective_isClosedImmersion {A B : Scheme.{u}} (j : A ⟶ B)
    [IsClosedImmersion j] [Surjective j] [IsLocallyNoetherian B] [IsAffine A] : IsAffine B :=
  have : IsNoetherian B := (isNoetherian_iff B).2 ⟨inferInstance, compactSpace_of_surjective j⟩
  DCAG.AlgebraicGeometry.AffineFromFiniteSurjective.isAffine_of_isFinite_surjective j

variable {Z X : Scheme.{u}} (i : Z ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- For every section `t` of a positive power of `i^* L` with affine nonvanishing locus there is a
section of a positive power of `L` the nonvanishing locus of which has the same inverse image.  A
section whose restriction is a power of `t` has this property. -/
def SectionsLiftAfterPower : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ t : Γ(tensorPowModule Z (DCAG.AmpleLocallyClosed.pullbackModule i L)
      (n : ℤ), ⊤),
    IsAffineOpen (powNonvanishingOpen Z (DCAG.AmpleLocallyClosed.pullbackModule i L) n t) →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ t' : Γ(tensorPowModule X L (m : ℤ), ⊤),
        i ⁻¹ᵁ powNonvanishingOpen X L m t' =
          powNonvanishingOpen Z (DCAG.AmpleLocallyClosed.pullbackModule i L) n t

/-- An open is affine if its inverse image under a surjective closed immersion is, on a locally
Noetherian scheme. -/
theorem isAffineOpen_of_isAffineOpen_preimage [IsClosedImmersion i] [Surjective i]
    [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen (i ⁻¹ᵁ U)) : IsAffineOpen U :=
  have : IsClosedImmersion (i ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance U
  have : Surjective (i ∣_ U) := IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance U
  have : IsAffine (i ⁻¹ᵁ U).toScheme := hU
  isAffine_of_surjective_isClosedImmersion (i ∣_ U)

/-- **Ampleness along a surjective closed immersion.**  Let `i : Z ⟶ X` be a surjective closed
immersion onto a locally Noetherian scheme.  If `i^* L` is ample and its sections lift up to powers,
then `L` is ample. -/
theorem isAmple_of_isAmple_modulePullback [IsClosedImmersion i] [Surjective i]
    [IsLocallyNoetherian X] (hlift : SectionsLiftAfterPower i L)
    (h : IsAmple Z ((modulePullback i.toLRSHom.toShHom).obj L)) : IsAmple X L := by
  have := h.compactSpace
  refine (isAmple_iff_forall_affine_nonvanishingOpen X L).2
    ⟨compactSpace_of_surjective i, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := i.surjective x
  obtain ⟨n, hn, t, haff, hzt⟩ := DCAG.AmpleTheory.IsAmple.exists_affine_nonvanishingOpen Z
    (DCAG.AmpleLocallyClosed.pullbackModule i L) h z
  obtain ⟨m, hm, t', he⟩ := hlift n hn t haff
  have hzt' : z ∈ i ⁻¹ᵁ powNonvanishingOpen X L m t' := he ▸ hzt
  exact ⟨m, hm, t', isAffineOpen_of_isAffineOpen_preimage i (he ▸ haff), hzt'⟩

end DCAG.AmpleSurjectiveThickening
