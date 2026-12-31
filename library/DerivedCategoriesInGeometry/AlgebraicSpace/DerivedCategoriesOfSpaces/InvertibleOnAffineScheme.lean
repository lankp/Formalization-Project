/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDualizingPair
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineDerivedPresentation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.PullbackIsoInvertible
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.InvertibleObjectFunctor
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualIsPerfect
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal

/-!
# Invertible objects on an affine scheme and on its small étale site

Let `V` be an affine scheme and `ε^* : D(𝒪_V) ⥤ D(𝒪_{h_V})` the pullback to the small étale site
of the algebraic space of `V`.  An object `M` of `D(𝒪_V)` with quasi-coherent cohomology sheaves is
invertible for the derived tensor product if and only if `ε^*M` is.  Both `D_QCoh(𝒪_V)` and
`D_QCoh(𝒪_{h_V})` are equivalent to `D(Γ(V, 𝒪_V))`, compatibly with the derived tensor products,
and an invertible object is perfect, so that its inverse has quasi-coherent cohomology sheaves.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isInvertible_tilde_obj_iff`: the case of `D(R)` and
  `D(𝒪_{Spec R})`.
* `AlgebraicGeometry.Space.isInvertible_representedAffineDerivedAssociated_obj_iff`: the case of
  `D(Γ(V, 𝒪_V))` and `D(𝒪_{h_V})`.
* `AlgebraicGeometry.Space.isInvertible_representedDerivedAssociatedModule_obj_iff`: the case of
  `D(𝒪_V)` and `D(𝒪_{h_V})`.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

/-- An invertible object of `D(𝒪_X)` has quasi-coherent cohomology sheaves. -/
theorem isQuasicoherent_homology_of_isInvertible (X : Scheme.{u}) (E : DerivedCategory X.Modules)
    (hE : letI := derivedMonoidal X; IsInvertible E) (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent := by
  obtain ⟨N, ⟨p⟩⟩ := @IsInvertible.exists_exactPairing _ _
    (DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory X.toRingedSpace) E hE
  exact PerfectApproximation.isQuasicoherent_homology_of_isPerfect X E
    (DCAG.Cohomology.LeftDualPerfect.isPerfect_of_exactPairing X.toRingedSpace E N p) n

attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

/-- Let `R` be a commutative ring and `N` an object of `D(R)`.  The associated object `Ñ` of
`D(𝒪_{Spec R})` is invertible if and only if `N` is: `N ↦ Ñ` is fully faithful with essential image
`D_QCoh(𝒪_{Spec R})` ([Stacks, Tag 06Z0]) and carries tensor products to tensor products
([Stacks, Tag 08DX]). -/
theorem isInvertible_tilde_obj_iff (R : CommRingCat.{u}) (N : DerivedCategory (ModuleCat.{u} R)) :
    letI := canonicalDerivedMonoidalStructure.{u, u} (R : Type u)
    letI := derivedMonoidal (Spec R)
    IsInvertible ((tilde.functor R).mapDerivedCategory.obj N) ↔ IsInvertible N := by
  let _ := canonicalDerivedMonoidalStructure.{u, u} (R : Type u)
  let _ := derivedMonoidal (Spec R)
  refine isInvertible_obj_iff_of_tensorIso (tilde.functor R).mapDerivedCategory
    (tildeMapDerivedCategoryFullyFaithful R)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso (Spec R).sheaf ≪≫
      (DCAG.Duality.derivedTildeUnitIsoStandard R).symm)
    (fun Y Z ↦ ((DCAG.SheafOfModules.derivedTensorMonoidalIso (Spec R).sheaf).app _).app _ ≪≫
      (DCAG.Duality.derivedTildeTensorIsoStandard R Y Z).symm) (fun L hL ↦ ?_) N
  exact exists_iso_tilde_mapDerivedCategory R L
    (isQuasicoherent_homology_of_isInvertible _ L hL)

attribute [local instance] preservesFiniteLimits_modulesPullback_of_flat
  preservesFiniteColimits_modulesPullback Scheme.Modules.instAdditivePullback

/-- For an isomorphism `f` of schemes with inverse `g`, `f^*g^*M ≅ M`. -/
theorem nonempty_pullback_mapDerivedCategory_obj_iso {V W : Scheme.{u}} (f : V ≅ W)
    (M : DerivedCategory V.Modules) :
    Nonempty ((pullback f.hom).mapDerivedCategory.obj
      ((pullback f.inv).mapDerivedCategory.obj M) ≅ M) :=
  ⟨((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
      (pullback f.inv) (pullback f.hom)).symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ (𝟭 V.Modules)
      (pullbackComp f.hom f.inv ≪≫ pullbackCongr f.hom_inv_id ≪≫ pullbackId V) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso).app M⟩

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `V` be the affine scheme underlying `T`, with ring of functions `A`, and `N` an object of
`D(A)`.  The associated object of `D(𝒪_{h_T})` is invertible if and only if `N` is
(AxiomMath's `representedAffineDerivedTensorBifunctorIso`). -/
theorem isInvertible_representedAffineDerivedAssociated_obj_iff (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (N : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))) :
    letI := canonicalDerivedMonoidalStructure.{u, u} Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)
    letI := (smallEtaleDerivedTensorProduct B S hS
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).monoidal
    IsInvertible (C := DerivedModules B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
      ((representedAffineDerivedAssociated B S hS T).obj N) ↔ IsInvertible N := by
  let A := Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)
  let _ := canonicalDerivedMonoidalStructure.{u, u} A
  let _ : MonoidalCategory
      (DerivedModules B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) :=
    (smallEtaleDerivedTensorProduct B S hS
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).monoidal
  refine isInvertible_obj_iff_of_tensorIso (representedAffineDerivedAssociated B S hS T)
    (representedAffineDerivedAssociatedFullyFaithful B S hS T)
    ((representedAffineDerivedAssociatedSingleUnitIso B S hS T 0).symm ≪≫
      (representedAffineDerivedAssociated B S hS T).mapIso
        (canonicalDerivedMonoidalUnitIso.{u, u} A ≪≫
          (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso
            (ULift.moduleEquiv : ULift.{u} A ≃ₗ[A] A).toModuleIso).symm)
    (fun Y Z ↦ ((representedAffineDerivedTensorBifunctorIso B S hS T).app Y).app Z ≪≫
      (representedAffineDerivedAssociated B S hS T).mapIso
        (((canonicalDerivedMonoidalTensorIso.{u, u} A).app Y).app Z ≪≫
          DCAG.Duality.derivedTensorGeneralCompare A
            (canonicalDerivedTensorProductGeneral.{u, u} A)
            (canonicalDerivedTensorProduct A).toGeneral Y Z).symm)
    (fun L hL ↦ ?_) N
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS T L
    (qcohDerived_of_isPerfect_derivedCategoryB ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ L
      (isPerfect_of_isInvertible ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ L hL))
  exact ⟨_, ⟨asIso ((representedAffineDerivedAdjunction B S hS T).counit.app L)⟩⟩

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule
  AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat
  AlgebraicGeometry.preservesFiniteColimits_modulesPullback
    AlgebraicGeometry.Scheme.Modules.instAdditivePullback

/-- Let `V` be the affine scheme underlying `T`, with ring of functions `A`. If `N` in `D(A)`
corresponds to `M` in `D(𝒪_V)`, the object of `D(𝒪_{h_T})` associated with `N` is the pullback of
`M` to the small étale site of `h_T`. -/
theorem nonempty_representedAffineDerivedAssociated_obj_iso (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    {M : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules}
    {N : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))}
    (e : (tilde.functor Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)).mapDerivedCategory.obj N ≅
      (Scheme.Modules.pullback
        ((BigFppfOver.toScheme B S hS).obj T).isoSpec.inv).mapDerivedCategory.obj M) :
    Nonempty ((representedAffineDerivedAssociated B S hS T).obj N ≅
      (representedDerivedAssociatedModule B S hS T).obj M) := by
  let V := (BigFppfOver.toScheme B S hS).obj T
  obtain ⟨e₁⟩ := Scheme.Modules.nonempty_pullback_mapDerivedCategory_obj_iso V.isoSpec M
  exact ⟨((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (tilde.functor Γ(V, ⊤))
        (Scheme.Modules.pullback V.isoSpec.hom ⋙ representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T))).app N ≪≫
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
        (Scheme.Modules.pullback V.isoSpec.hom) (representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T))).app _) ≪≫
    (representedDerivedAssociatedModule B S hS T).mapIso
      ((Scheme.Modules.pullback V.isoSpec.hom).mapDerivedCategory.mapIso e ≪≫ e₁)⟩

/-- Let `V` be the affine scheme underlying `T` and `M` an object of `D(𝒪_V)` with quasi-coherent
cohomology sheaves.  Its pullback `ε^*M` to the small étale site of the algebraic space `h_T` is
invertible if and only if `M` is. -/
theorem isInvertible_representedDerivedAssociatedModule_obj_iff (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (M : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hM : ∀ n : ℤ, ((DerivedCategory.homologyFunctor _ n).obj M).IsQuasicoherent) :
    letI := (smallEtaleDerivedTensorProduct B S hS
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).monoidal
    letI := Scheme.Modules.derivedMonoidal ((BigFppfOver.toScheme B S hS).obj T)
    IsInvertible (C := DerivedModules B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
      ((representedDerivedAssociatedModule B S hS T).obj M) ↔ IsInvertible M := by
  let V := (BigFppfOver.toScheme B S hS).obj T
  let A := Γ(V, ⊤)
  let _ := canonicalDerivedMonoidalStructure.{u, u} A
  let _ := Scheme.Modules.derivedMonoidal V
  let _ := Scheme.Modules.derivedMonoidal (Spec A)
  let _ : MonoidalCategory (DerivedModules B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T)) :=
    (smallEtaleDerivedTensorProduct B S hS
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).monoidal
  obtain ⟨e₁⟩ := Scheme.Modules.nonempty_pullback_mapDerivedCategory_obj_iso V.isoSpec M
  obtain ⟨N, ⟨e₂⟩⟩ := exists_iso_tilde_mapDerivedCategory A
    ((Scheme.Modules.pullback V.isoSpec.inv).mapDerivedCategory.obj M)
    (isQuasicoherent_homology_mapDerivedCategory (Scheme.Modules.pullback V.isoSpec.inv)
      (fun F hF ↦ DCAG.Modules.isQuasicoherent_pullback V.isoSpec.inv F hF) hM)
  obtain ⟨e₃⟩ := nonempty_representedAffineDerivedAssociated_obj_iso T e₂
  have h₁ : IsInvertible M ↔ IsInvertible ((tilde.functor A).mapDerivedCategory.obj N) :=
    ⟨fun h ↦ isInvertible_of_iso e₂.symm
        (DCAG.SheafOfModules.PullbackIsoTensor.isInvertible_pullback V.isoSpec.inv M h),
      fun h ↦ isInvertible_of_iso
        ((Scheme.Modules.pullback V.isoSpec.hom).mapDerivedCategory.mapIso e₂ ≪≫ e₁)
        (DCAG.SheafOfModules.PullbackIsoTensor.isInvertible_pullback V.isoSpec.hom _ h)⟩
  rw [h₁, Scheme.Modules.isInvertible_tilde_obj_iff,
    ← isInvertible_representedAffineDerivedAssociated_obj_iff]
  exact ⟨isInvertible_of_iso e₃.symm, isInvertible_of_iso e₃⟩

end AlgebraicGeometry.Space
