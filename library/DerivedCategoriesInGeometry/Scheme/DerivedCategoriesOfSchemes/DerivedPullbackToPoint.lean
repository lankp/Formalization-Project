/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorResidueField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.InvertibleHomologySingle
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineOfModuleCategory
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput

/-!
# The derived pullback to the spectrum of a field

Let $h \colon \operatorname{Spec}(K) \to Y$ be a morphism from the spectrum of a field to a
Noetherian scheme, with image $y$, and $\omega$ a pseudo-coherent complex on $Y$ such that
$\omega_y \cong \mathcal{O}_{Y,y}[n]$.  Then
$\mathbf{L}h^*\omega \cong \mathcal{O}_{\operatorname{Spec}(K)}[n]$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_Spec_iso_unit_shift`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {K : Type u} [Field K]

/-- A coherent module on the spectrum of a field whose stalk is free of rank one is isomorphic to
the structure sheaf. -/
theorem nonempty_iso_unit_of_stalk_iso (N : (Spec (.of K)).Modules) [N.IsCoherent]
    (h : ∀ p : Spec (.of K), Nonempty ((DCAG.ModuleSkyscraper.modulesStalkFunctor _ p).obj N ≅
      ModuleCat.of ((Spec (.of K)).presheaf.stalk p) ((Spec (.of K)).presheaf.stalk p))) :
    Nonempty (N ≅ SheafOfModules.unit (Spec (.of K)).ringCatSheaf) := by
  have : DCAG.SheafOfModules.IsInvertible (Spec (.of K)).presheaf
      (Spec (.of K)).ringCatSheaf.2 N :=
    DCAG.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one _ N
    (AffineOfModuleCategory.isFiniteLocallyFreeOfRank_of_closedPoint_stalks N
      (SheafOfModules.isFinitePresentation_of_isCoherent N) 1 fun p _ ↦
        ⟨AffineOfModuleCategory.stalkLinearEquivOverRingCatStalk N p
          ((h p).some.toLinearEquiv.trans
            (Finsupp.uniqueLinearEquiv _ _ (default : ULift.{u} (Fin 1))).symm)⟩)
  exact nonempty_iso_unit_of_isInvertible_spec_isLocalRing K N

/-- **The derived pullback to the spectrum of a field.**  Let
$h \colon \operatorname{Spec}(K) \to Y$ be a morphism to a Noetherian scheme and $\omega$ a
pseudo-coherent complex on $Y$ whose stalk at the image $y$ of $h$ is $\mathcal{O}_{Y,y}[n]$.  Then
$\mathbf{L}h^*\omega \cong \mathcal{O}_{\operatorname{Spec}(K)}[n]$. -/
theorem nonempty_derivedPullback_Spec_iso_unit_shift {Y : Scheme.{u}}
    (h : Spec (.of K) ⟶ Y) {ω : DerivedCategory Y.Modules}
    (hω : RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) ω) (n : ℤ)
    (e : ∀ p : Spec (.of K), Nonempty ((derivedStalkFunctor (h p)).obj ω ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (Y.presheaf.stalk (h p)) (Y.presheaf.stalk (h p))))⟦n⟧)) :
    Nonempty ((derivedPullback h).obj ω ≅ ((DerivedCategory.singleFunctor _ 0).obj
      (SheafOfModules.unit (Spec (.of K)).ringCatSheaf))⟦n⟧) := by
  let M := (derivedPullback h).obj ω
  have hp : RingedSpace.IsPseudoCoherent (X := (Spec (.of K)).toRingedSpace) M :=
    RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback h.toLRSHom.toShHom _ hω
  have hM := (isPseudoCoherent_iff_boundedAbove_coherent_homology _
    ⟨M, isQuasicoherentDerived_of_isPseudoCoherent _ M hp⟩).1 hp
  have hs (p : Spec (.of K)) := (Dualizing.exists_iso_single_iff_homology
    ((derivedStalkFunctor p).obj M) (ModuleCat.of ((Spec (.of K)).presheaf.stalk p)
      ((Spec (.of K)).presheaf.stalk p)) (-n)).1 (by
    obtain ⟨e⟩ := e p
    obtain ⟨s⟩ := DerivedCategory.nonempty_extendScalars_self_shift_iso (h.stalkMap p).hom n
    exact ⟨(derivedPullbackStalkIso h p).app ω ≪≫ (totalDerivedExtensionScalars.{u, u, u}
      (h.stalkMap p).hom).functor.mapIso e ≪≫ s ≪≫
        ((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by lia)).app _⟩)
  let c (p : Spec (.of K)) (i : ℤ) := ((DCAG.ModuleSkyscraper.modulesStalkFunctor
    (Spec (.of K)) p).mapDerivedCategoryHomologyIso i).app M
  have hz (i : ℤ) (hi : i ≠ -n) : IsZero ((DerivedCategory.homologyFunctor _ i).obj M) := by
    refine SheafOfModules.isZero_of_supp_eq_empty _ (Set.eq_empty_of_forall_notMem fun p hp ↦ ?_)
    exact @not_subsingleton _ ((SheafOfModules.mem_supp_iff_nontrivial_stalk _ p).1 hp)
      (ModuleCat.subsingleton_of_isZero (((hs p).1 i hi).of_iso (c p i).symm))
  obtain ⟨i⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ _ hz
  have := hM.2 (-n)
  obtain ⟨j⟩ := nonempty_iso_unit_of_stalk_iso ((DerivedCategory.homologyFunctor _ (-n)).obj M)
    fun p ↦ ⟨(c p (-n)).symm ≪≫ (hs p).2.some⟩
  exact ⟨i ≪≫ (DerivedCategory.singleFunctor _ (-n)).mapIso j ≪≫
    (((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by lia)).app _).symm⟩

end AlgebraicGeometry.Scheme.Modules
