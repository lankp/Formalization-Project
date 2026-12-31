/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.Divisors.IdealSheafSections
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions

/-!
# Bounded quasi-coherent complexes on the spectrum of a field

Over a field `k`, a complex of vector spaces with bounded cohomology is the direct sum of its
shifted cohomologies, and each of these is free.  Through the equivalence `D(k) ≌ D_qc(Spec k)`,
on the small étale site of the algebraic space `Spec k`, every object of `D_qc(Spec k)` with bounded
cohomology is a finite direct sum of shifts of direct sums of copies of the structure sheaf.

## Main results

* `DerivedCategory.exists_iso_biproduct_single_sigma_of_isField`: the statement for `D(k)`.
* `AlgebraicGeometry.Space.exists_iso_biproduct_single_sigma_structureModule_of_isField`: the
  statement for `D_qc(Spec k)`.
* `AlgebraicGeometry.Space.prop_obj_of_forall_prop_obj_single_sigma_structureModule_of_isField`: a
  triangulated subcategory containing the images of the `𝒪^{(I)}[-n]` contains the images of all
  bounded objects.

## Implementation notes

The splitting is AxiomMath's
`DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_two_eq_zero`
(Stacks 0EWX), and the equivalence is AxiomMath's
`AlgebraicGeometry.Space.representedAffineDerivedEquivalence`.  The object `M[-i]` is written
`(DerivedCategory.singleFunctor _ i).obj M`.

## References

* [Stacks Project, Tag 0EWX](https://stacks.math.columbia.edu/tag/0EWX)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- **A bounded complex of vector spaces is a finite sum of shifted free modules**: for a field `k`
and `V ∈ D(k)` with cohomology in degrees `[a, b]`, `V ≅ ⨁ i ∈ [a, b], k^{(I i)}[-i]`
(Stacks 0EWX, as every `k`-module is projective, and a vector space has a basis). -/
theorem DerivedCategory.exists_iso_biproduct_single_sigma_of_isField {R : Type u} [CommRing R]
    (hR : IsField R) (V : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) [V.IsGE a] [V.IsLE b] :
    ∃ I : ℤ → Type u, Nonempty (V ≅ ⨁ fun i : Finset.Icc a b ↦
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) i.1).obj
        (∐ fun _ : I i.1 ↦ ModuleCat.of R R)) := by
  classical
  let _ := hR.toField
  let _ := HasExt.standard (ModuleCat.{u} R)
  obtain ⟨e⟩ := nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_two_eq_zero V a b
    fun _ M e ↦ by
      have : Projective M := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace R M)
      exact Abelian.Ext.eq_zero_of_projective e
  let H (i : ℤ) := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj V
  let c (i : ℤ) : (∐ fun _ : Module.Basis.ofVectorSpaceIndex R (H i) ↦ ModuleCat.of R R) ≅ H i :=
    (ModuleCat.coprodIsoDirectSum _) ≪≫
      ((finsuppLEquivDirectSum R R _).symm.trans
        (Module.Basis.ofVectorSpace R (H i)).repr.symm).toModuleIso
  exact ⟨fun i ↦ Module.Basis.ofVectorSpaceIndex R (H i),
    ⟨e ≪≫ biproduct.mapIso fun i ↦ (DerivedCategory.singleFunctor _ i.1).mapIso (c i.1).symm⟩⟩

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- For an affine `U` and `E ∈ D_qc(h_U)` in degrees `≤ b`, `RΓ(E)` is in degrees `≤ b`. -/
theorem isLE_representedAffineDerivedSections_obj
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) (b : ℤ)
    [E.IsLE b] : ((representedAffineDerivedSections B S hS U).obj E).IsLE b := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  let V := (representedAffineDerivedSections B S hS U).obj E
  rw [DerivedCategory.isLE_iff]
  intro n hn
  have h : IsZero ((representedAffineAssociated B S hS U).obj
      ((DerivedCategory.homologyFunctor _ n).obj V)) :=
    (DerivedCategory.isZero_of_isLE E b n hn).of_iso
      (((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso n).symm.app V ≪≫
        (DerivedCategory.homologyFunctor _ n).mapIso
          (asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)))
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact (representedAffineAssociatedFullyFaithful B S hS U).map_injective
    (by rw [CategoryTheory.Functor.map_id, h, Functor.map_zero])

/-- A direct sum of copies of the structure sheaf of `h_U`, for `U` affine, is quasi-coherent. -/
theorem isQuasicoherentOnSite_sigma_structureModule (I : Type u) :
    (∐ fun _ : I ↦ structureModule
      ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).IsQuasicoherentOnSite := by
  have : PreservesColimitsOfSize.{u, u} (representedAffineAssociated B S hS U) :=
    (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (PreservesCoproduct.iso (representedAffineAssociated B S hS U) _ ≪≫
      Sigma.mapIso fun _ ↦ representedAffineAssociatedObjUnitIso B S hS U)
    (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U _)

/-- **`D^b_qc` of the spectrum of a field**: if the ring of `U` is a field, every `E ∈ D_qc(h_U)`
with cohomology in degrees `[a, b]` is a finite sum `⨁ i ∈ [a, b], 𝒪^{(I i)}[-i]`. -/
theorem exists_iso_biproduct_single_sigma_structureModule_of_isField
    (hU : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) (a b : ℤ)
    [E.IsGE a] [E.IsLE b] :
    ∃ I : ℤ → Type u, Nonempty (E ≅ ⨁ fun i : Finset.Icc a b ↦
      (DerivedCategory.singleFunctor _ i.1).obj
        (∐ fun _ : I i.1 ↦ structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)) := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  have := isGE_representedAffineDerivedSections_obj B S hS U E a
  have := isLE_representedAffineDerivedSections_obj U E hE b
  obtain ⟨I, ⟨e⟩⟩ := DerivedCategory.exists_iso_biproduct_single_sigma_of_isField hU
    ((representedAffineDerivedSections B S hS U).obj E) a b
  let Φ := representedAffineDerivedAssociated B S hS U
  have : PreservesColimitsOfSize.{u, u} (representedAffineAssociated B S hS U) :=
    (representedAffineAssociatedAdjunction B S hS U).leftAdjoint_preservesColimits
  exact ⟨I, ⟨(asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)).symm ≪≫
    Φ.mapIso e ≪≫ Φ.mapBiproduct _ ≪≫ biproduct.mapIso fun i ↦
      ((representedAffineAssociated B S hS U).mapDerivedCategorySingleFunctor i.1).app _ ≪≫
        (DerivedCategory.singleFunctor _ i.1).mapIso
          (PreservesCoproduct.iso (representedAffineAssociated B S hS U) _ ≪≫
            Sigma.mapIso fun _ ↦ representedAffineAssociatedObjUnitIso B S hS U)⟩⟩

/-- **Dévissage on the spectrum of a field**: let the ring of `U` be a field, `F` an additive
functor on `D(h_U)` and `P` a triangulated subcategory of its target, closed under isomorphisms.  If
`F` maps `𝒪^{(I)}[-n]` into `P` for all `I` and `n`, then it maps every object of `D_qc(h_U)` with
bounded cohomology into `P`. -/
theorem prop_obj_of_forall_prop_obj_single_sigma_structureModule_of_isField
    (hU : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) {T : Type*} [Category T]
    [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (P : ObjectProperty T) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (F : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ⥤ T) (hF : F.Additive)
    (h : ∀ (I : Type u) (n : ℤ), P (F.obj ((DerivedCategory.singleFunctor _ n).obj
      (∐ fun _ : I ↦ structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩))))
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) (a b : ℤ)
    (ha : E.IsGE a) (hb : E.IsLE b) : P (F.obj E) := by
  obtain ⟨I, ⟨e⟩⟩ := exists_iso_biproduct_single_sigma_structureModule_of_isField U hU E hE a b
  let e' := (F.mapBiproduct fun i : Finset.Icc a b ↦ (DerivedCategory.singleFunctor _ i.1).obj
    (∐ fun _ : I i.1 ↦ structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩))
  exact P.prop_of_iso (F.mapIso e ≪≫ e').symm
    (P.prop_of_isLimit (biproduct.isLimit _) fun i ↦ h _ _)

end AlgebraicGeometry.Space
