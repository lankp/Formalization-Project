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
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedRestrictScalars
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.SupportedComparison
public import Preliminaries.CommutativeAlgebra.Length.FiniteLengthSerre
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.PowerTorsion
import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Lengths of the cohomology over an affine scheme

Let `X` be an affine scheme with ring of global functions `A`.  For `A` Noetherian and local, the
functor `RΓ(X, -)` takes the objects of `D^b_coh(X)` supported at the closed point to bounded
complexes whose cohomology modules have finite length.  For a closed immersion `g : X' ⟶ X` of
affine schemes and `E ∈ D_qc(X')`, the cohomology modules of `RΓ(X, Rg_*E)` and `RΓ(X', E)` have
the same length over the rings of global functions of `X` and of `X'`.

## Main results

* `DCAG.AlgebraicSpace.Affine.moduleFinite_homology_derivedSections`: the cohomology
  modules are finitely generated for `E ∈ D^b_coh(X)`.
* `DCAG.AlgebraicSpace.Affine.derivedSections_mem_isFiniteLength`: the finite length.
* `DCAG.AlgebraicSpace.Affine.nonempty_derivedSections_push_iso`: `RΓ(X, Rg_*E)` is the
  restriction of scalars of `RΓ(X', E)`.
* `DCAG.AlgebraicSpace.Affine.length_homology_derivedSections_push`: the lengths.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.6 and the proof
  of Lemma A.10.

## Tags

affine scheme, derived global sections, length, closed immersion
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U' U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')]

/-- For `E ∈ D_qc(X)` the counit `Φ(RΓ(X, E)) ⟶ E` is an isomorphism. -/
theorem nonempty_derivedAssociated_derivedSections_iso {E : D B S hS (space U)}
    (hE : Dqc (space U) E) :
    Nonempty ((derivedAssociated U).obj ((derivedSections U).obj E) ≅ E) :=
  have := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.2 E hE
  ⟨asIso ((derivedAssociatedAdjunction U).counit.app E)⟩

/-- For `A` Noetherian and `E ∈ D^b_coh(X)` the cohomology modules of `RΓ(X, E)` are finitely
generated. -/
theorem moduleFinite_homology_derivedSections [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)]
    {E : D B S hS (space U)}
    (hE : DerivedCategoryB.derivedCategoryBBounded (coh (space U)) E) (i : ℤ) :
    Module.Finite Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj ((derivedSections U).obj E)) := by
  have := (DirectImageLocalization.isWeakSerre_coh (space U)).isClosedUnderIsomorphisms
  obtain ⟨e⟩ := nonempty_derivedAssociated_derivedSections_iso (U := U) (E := E)
    fun n ↦ (hE.2 n).1
  obtain ⟨-, -, -, ⟨e'⟩⟩ := nonempty_homology_iso U e i
  exact (coh_associated_iff U _).1 ((coh (space U)).prop_of_iso e' (hE.2 i))

/-- For `A` a Noetherian local ring and `E ∈ D^b_coh(X)` supported at the closed point, the complex
`RΓ(X, E)` is bounded with cohomology modules of finite length. -/
theorem derivedSections_mem_isFiniteLength [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)]
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] {E : D B S hS (space U)}
    (hE : DerivedCategoryB.derivedCategoryBBounded (coh (space U)) E)
    (hs : supp (space U) E ⊆
      zeroLocusPoints U (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) :
    DerivedCategoryB.derivedCategoryBBounded
      (ModuleCat.isFiniteLength Γ((toScheme B S hS).obj U, ⊤)) ((derivedSections U).obj E) := by
  obtain ⟨e⟩ := nonempty_derivedAssociated_derivedSections_iso (U := U) (E := E)
    fun n ↦ (hE.2 n).1
  have h (i : ℤ) (hi : IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E)) :
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
        i).obj ((derivedSections U).obj E)) := by
    obtain ⟨-, -, ⟨e'⟩, -⟩ := nonempty_homology_iso U e i
    exact ((sections U).map_isZero hi).of_iso e'
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hE.1
  exact ⟨⟨⟨a, fun i hi ↦ h i (ha i hi)⟩, b, fun i hi ↦ h i (hb i hi)⟩,
    (supp_subset_zeroLocusPoints_maximalIdeal_iff U e hE).1 hs⟩

/-- For a morphism `g : X' ⟶ X` of affine schemes and `E ∈ D_qc(X')`, the complex `RΓ(X, Rg_*E)` is
the restriction of scalars of `RΓ(X', E)`. -/
theorem nonempty_derivedSections_push_iso (g : U' ⟶ U) {E : D B S hS (space U')}
    (hE : Dqc (space U') E) :
    Nonempty ((derivedSections U).obj ((push (schemeSpaceMap g)).obj E) ≅
      (derivedRestrictScalars g).obj ((derivedSections U').obj E)) := by
  obtain ⟨e⟩ := nonempty_derivedAssociated_derivedSections_iso hE
  have := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.1
    ((derivedRestrictScalars g).obj ((derivedSections U').obj E))
  exact ⟨(derivedSections U).mapIso ((push (schemeSpaceMap g)).mapIso e.symm ≪≫
    (asIso (derivedAssociatedPushMap g)).symm.app _) ≪≫
      (asIso ((derivedAssociatedAdjunction U).unit.app _)).symm⟩

/-- For a closed immersion `g : X' ⟶ X` of affine schemes and `E ∈ D_qc(X')`, the cohomology modules
of `RΓ(X, Rg_*E)` and of `RΓ(X', E)` have the same length. -/
theorem length_homology_derivedSections_push (g : U' ⟶ U)
    [IsClosedImmersion ((toScheme B S hS).map g)] {E : D B S hS (space U')}
    (hE : Dqc (space U') E) (i : ℤ) :
    Module.length Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj
          ((derivedSections U).obj ((push (schemeSpaceMap g)).obj E))) =
      Module.length Γ((toScheme B S hS).obj U', ⊤) ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)) i).obj ((derivedSections U').obj E)) := by
  obtain ⟨e⟩ := nonempty_derivedSections_push_iso g hE
  let φ := (representedAffineCommRingCatHom B S hS g).hom
  have hφ : Function.Surjective φ :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine ((toScheme B S hS).map g)).2
  let e' := (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
    i).mapIso e ≪≫ ((ModuleCat.restrictScalars φ).mapDerivedCategoryHomologyIso i).app _
  exact e'.toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective_of_addEquiv φ hφ (AddEquiv.refl _) fun _ _ ↦ rfl)

end DCAG.AlgebraicSpace.Affine
