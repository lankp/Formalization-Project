/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceQuasicoherentCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageVanishingOnCoveringChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardGlobalSections
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.InfinitesimalNeighbourhood
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Preliminaries.DerivedCategories.RightDerivedDeltaEpi
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.Tags.StacksAttribute
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic

/-!
# Cohomology of coherent modules supported on an affine closed subspace

A coherent module on a Noetherian algebraic space that is annihilated by a power of the ideal sheaf
of an affine closed subspace has no higher cohomology, and has a nonzero global section unless it is
zero.

## Main results

* `DCAG.AlgebraicSpace.isZero_rightDerived_and_not_isZero_of_isPowAnnihilated`

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DW, 08AM, 0A4K.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [local instance 6000] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- If `Iⁿ⁺¹` annihilates `M`, then `Iⁿ` annihilates `I M`. -/
theorem isPowAnnihilated_idealPowerMultiple_one (I : IdealSheaves B S hS X.1 X.2) (n : ℕ)
    (M : Space.Modules.{u, u} B S hS X.1 X.2) (hM : IsPowAnnihilated B S hS X.1 X.2 I (n + 1) M) :
    IsPowAnnihilated B S hS X.1 X.2 I n
      (idealPowerMultiple B S hS X.1 X.2 I 1 M).toSheafOfModules := by
  have hle : idealPowerMultiple B S hS X.1 X.2 I 1 M ≤ powAnnihilator B S hS X.1 X.2 I n M := by
    refine (idealPowerMultiple_le_iff B S hS X.1 X.2 I 1 M _).2 fun U ↦
      Submodule.smul_le.2 fun r hr x _ ↦ ?_
    intro V g s hs
    rw [map_smulₛₗ, smul_smul]
    refine hM V _ ?_ _
    rw [pow_add]
    exact Ideal.mul_mem_mul hs (chartRestrict_mem_chartIdeal_pow B S hS X.1 X.2 I g.unop 1 hr)
  exact fun U r hr x ↦ Subtype.ext
    (smul_eq_zero_of_isPowAnnihilatedSection B S hS X.1 X.2 I n M (hle (op U) x.2) r hr)

/-- A module annihilated by the first power of the ideal sheaf of a closed subspace `Z` is
annihilated by the kernel ideal of the inclusion of `Z`. -/
theorem annihilatedByKerIdeal_of_isPowAnnihilated_one (Z : ClosedSubspaces B S hS X.1)
    (M : Space.Modules.{u, u} B S hS X.1 X.2)
    (hM : IsPowAnnihilated B S hS X.1 X.2 (definingIdeals B S hS X Z) 1 M) :
    AnnihilatedByKerIdeal B S hS
      (ObjectProperty.homMk Z.1.ι : (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) M := by
  intro U a ha m
  have ha' : a ∈ (definingIdeals B S hS X Z).obj U := ha
  refine hM U.unop a ?_ m
  rw [pow_one]
  exact ha'

/-- Let `Z` be an affine closed subspace of a Noetherian algebraic space `X` and `M` a coherent
module annihilated by the ideal sheaf of `Z`.  Then `Hʲ(X, M) = 0` for `j > 0`, and `Γ(X, M) ≠ 0` if
`M ≠ 0`: `M` is the direct image of a coherent module on `Z` (AxiomMath's Stacks 08AM). -/
theorem isZero_rightDerived_and_not_isZero_of_isPowAnnihilated_one
    (hX : IsNoetherianSpace X) (Z : ClosedSubspaces B S hS X.1)
    (hZa : IsAffineSpace B S hS Z.1.toFunctor) (M : Space.Modules.{u, u} B S hS X.1 X.2)
    (hMc : IsCoherent B S hS X.1 X.2 M)
    (hM : IsPowAnnihilated B S hS X.1 X.2 (definingIdeals B S hS X Z) 1 M) :
    (∀ j, 0 < j → IsZero (((globalSectionsAb B S hS X).rightDerived j).obj M)) ∧
      (¬ IsZero M → ¬ IsZero ((globalSectionsAb B S hS X).obj M)) := by
  let W : AlgebraicSpaces B S hS := ⟨Z.1.toFunctor, Z.2.1⟩
  let i : W ⟶ X := ObjectProperty.homMk Z.1.ι
  have hi : IsClosedImmersion B S hS i.hom := Z.2.2
  have hW : IsNoetherianSpace W := isNoetherianSpace_of_isProperHom i hX
    (isProper_of_isClosedImmersion B S hS W.2 X.2 i.hom hi)
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal B S hS
    hW.2.2 i hi M hMc (annihilatedByKerIdeal_of_isPowAnnihilated_one Z M hM)
  have hVq := hV.toIsQuasicoherentOnSite
  refine ⟨fun j hj ↦ ?_, fun hM0 h ↦ hM0 ?_⟩
  · have h := isZero_rightDerived_globalSections_modulePushforward_of_isAffineHom i
      (isFinite_of_isClosedImmersion B S hS i.hom hi).isAffineHom hZa V hVq j hj
    refine ((Functor.map_isZero (forget₂ _ AddCommGrpCat.{u + 1}) h).of_iso
      ((Functor.rightDerivedCompIso (DCAG.Cohomology.SiteModules.globalSectionsFunctor _)
        (forget₂ _ AddCommGrpCat.{u + 1}) j).app _)).of_iso
      (((globalSectionsAb B S hS X).rightDerived j).mapIso e.symm)
  · have h1 : IsZero ((globalSectionsAb B S hS W).obj V) :=
      (h.of_iso ((globalSectionsAb B S hS X).mapIso e)).of_iso
        ((globalSectionsModulePushforwardIso B S hS i).app V).symm
    have hV0 : IsZero V := by
      refine isZero_of_isAffineSpace_of_isZero_globalSections B S hS W hZa V hVq ?_
      exact ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.subsingleton_of_isZero h1)
    have := modulePushforward_additive B S hS i
    exact ((modulePushforward B S hS i).map_isZero hV0).of_iso e.symm

/-- A module annihilated by the zeroth power of an ideal sheaf is zero. -/
private lemma isZero_of_isPowAnnihilated_zero (I : IdealSheaves B S hS X.1 X.2)
    (M : Space.Modules.{u, u} B S hS X.1 X.2) (hM : IsPowAnnihilated B S hS X.1 X.2 I 0 M) :
    IsZero M := by
  rw [← Space.idealPowerMultiple_eq_bot_iff, idealPowerMultiple_eq_idealPowSubmodule,
    idealPowSubmodule_zero] at hM
  rw [IsZero.iff_id_eq_zero]
  refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
  ext s
  exact mem_bot_obj_iff.1 (hM ▸ (DCAG.SheafOfModules.mem_top_obj s))

/-- Let `0 ⟶ N ⟶ M ⟶ Q ⟶ 0` be a short exact sequence of modules on `X`.  If `Hʲ(X, N)` and
`Hʲ(X, Q)` vanish for `j > 0`, and `Γ(X, N)` and `Γ(X, Q)` are nonzero unless `N` or `Q`,
respectively, is zero, then `Hʲ(X, M)` vanishes for `j > 0`, and `Γ(X, M)` is nonzero unless `M` is
zero. -/
private lemma isZero_rightDerived_and_not_isZero_of_shortExact
    {T : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2)} (hT : T.ShortExact)
    (hN : (∀ j, 0 < j → IsZero (((globalSectionsAb B S hS X).rightDerived j).obj T.X₁)) ∧
      (¬ IsZero T.X₁ → ¬ IsZero ((globalSectionsAb B S hS X).obj T.X₁)))
    (hQ : (∀ j, 0 < j → IsZero (((globalSectionsAb B S hS X).rightDerived j).obj T.X₃)) ∧
      (¬ IsZero T.X₃ → ¬ IsZero ((globalSectionsAb B S hS X).obj T.X₃))) :
    (∀ j, 0 < j → IsZero (((globalSectionsAb B S hS X).rightDerived j).obj T.X₂)) ∧
      (¬ IsZero T.X₂ → ¬ IsZero ((globalSectionsAb B S hS X).obj T.X₂)) := by
  have hadd : (globalSectionsAb B S hS X).Additive := inferInstance
  have := enoughInjectives_modules B S hS X.1 X.2
  refine ⟨fun j hj ↦ DCAG.Cohomology.RightDerivedDelta.isZero_rightDerived_X₂ hT _ j
    (hN.1 j hj) (hQ.1 j hj), fun hM0 h ↦ ?_⟩
  have hg : Epi ((globalSectionsAb B S hS X).map T.g) :=
    DCAG.Cohomology.RightDerivedDelta.epi_map_g_of_isZero_rightDerived_one hT _
      (hN.1 1 zero_lt_one)
  by_cases hQ0 : IsZero T.X₃
  · have : IsIso T.f := hT.isIso_f_iff.2 hQ0
    exact hN.2 (fun hN ↦ hM0 (hN.of_iso (asIso T.f).symm))
      (h.of_iso ((globalSectionsAb B S hS X).mapIso (asIso T.f)))
  · exact hQ.2 hQ0 (IsZero.of_epi ((globalSectionsAb B S hS X).map T.g) h)

/-- Let `Z` be an affine closed subspace of a Noetherian algebraic space `X`, with ideal sheaf `I`,
and `M` a coherent module with `Iⁿ M = 0`.  Then `Hʲ(X, M) = 0` for `j > 0`, and `Γ(X, M) ≠ 0` if
`M ≠ 0`. -/
theorem isZero_rightDerived_and_not_isZero_of_isPowAnnihilated
    (hX : IsNoetherianSpace X) (Z : ClosedSubspaces B S hS X.1)
    (hZa : IsAffineSpace B S hS Z.1.toFunctor) (n : ℕ) (M : Space.Modules.{u, u} B S hS X.1 X.2)
    (hMc : IsCoherent B S hS X.1 X.2 M)
    (hM : IsPowAnnihilated B S hS X.1 X.2 (definingIdeals B S hS X Z) n M) :
    (∀ j, 0 < j → IsZero (((globalSectionsAb B S hS X).rightDerived j).obj M)) ∧
      (¬ IsZero M → ¬ IsZero ((globalSectionsAb B S hS X).obj M)) := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have hadd : (globalSectionsAb B S hS X).Additive := inferInstance
  induction n generalizing M with
  | zero =>
    have h0 : IsZero M := isZero_of_isPowAnnihilated_zero _ M hM
    exact ⟨fun j _ ↦ Functor.map_isZero _ h0, fun h ↦ (h h0).elim⟩
  | succ n ih =>
    let I := definingIdeals B S hS X Z
    have hI := isQuasicoherentOnSite_definingIdeals B S hS X Z
    let N := (idealPowerMultiple B S hS X.1 X.2 I 1 M).toSheafOfModules
    let Q := idealPowerQuotient B S hS X.1 X.2 I 1 M
    have hN := ih N (isCoherent_idealPowerMultiple B S hS X.1 X.2 I hI M hMc 1)
      (isPowAnnihilated_idealPowerMultiple_one I n M hM)
    have hQ := isZero_rightDerived_and_not_isZero_of_isPowAnnihilated_one hX Z hZa Q
      (isCoherent_idealPowerQuotient B S hS X.1 X.2 I hI M hMc 1)
      (isPowAnnihilated_idealPowerQuotient B S hS X.1 X.2 I 1 M)
    let ι : N ⟶ M := (idealPowerMultiple B S hS X.1 X.2 I 1 M).ι
    let T := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hT : T.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι)
        mono_f := inferInstanceAs (Mono (idealPowerMultiple B S hS X.1 X.2 I 1 M).ι) }
    exact isZero_rightDerived_and_not_isZero_of_shortExact (T := T) hT hN hQ

end DCAG.AlgebraicSpace
