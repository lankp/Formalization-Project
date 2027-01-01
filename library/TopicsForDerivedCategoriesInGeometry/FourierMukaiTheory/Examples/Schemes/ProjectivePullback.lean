/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectionFormulaStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.LowerShriekCovariance
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpaceCoefficient.CoefficientTwist
public import Preliminaries.CommutativeAlgebra.TrivSqZeroExt
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
public import SchemeTheory.PropertiesOfSchemes.Noetherian
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Schemes.OpenClosedPushforward
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpaceCoefficient.UnitStructureSheaf
import Preliminaries.CohomologyOfSheaves.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai
import SchemeTheory.AlgebraicAndFormalGeometry.AmpleFormalSystemAmbient
import SchemeTheory.MorphismsOfSchemes.LocalCompleteIntersection
import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Schemes.DualNumbers
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedInvariance

/-!
# The pullback to projective space

Let `p : X ⟶ Y` be a proper flat morphism of Noetherian schemes with `Rp_*𝒪_X ≅ 𝒪_Y`.  By the
projection formula `Rp_*Lp^*K ≅ K`, so `p^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(X)` is fully faithful.  An example
is `p : ℙⁿ_R ⟶ Spec R` for a Noetherian ring `R`.

For `R = k[ε]`, with `k` a field, both schemes are proper over `k` and local complete intersections,
and neither is regular.

## Main results

* `DCAG.Examples.full_and_faithful_boundedCoherentPullback`: the functor `p^*`.
* `DCAG.Examples.nonempty_derivedPushforwardModules_unit_iso`: `Rp_*𝒪 ≅ 𝒪` for projective
  space over an affine scheme.
* `DCAG.Examples.boundedCoherentPullback_projectiveSpace_dualNumber`: the example over
  `k[ε]`.

### Hypotheses shown to hold together

* [Lan26l, Corollary 1.4]: an exact fully faithful `k`-linear functor `Dᵇ_coh(Y₁) ⥤ Dᵇ_coh(Y₂)`
  for proper schemes over a field, with `Y₂` a local complete intersection of larger dimension than
  `Y₁`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Corollary 1.4.
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.CompleteIntersection
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  DCAG.Cohomology.DerivedProjectionFormula
open DCAG.AlgebraicGeometry.AffinePullbackPushforwardTensor
  (isIso_projectionFormulaMap_singleUnit)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor canonicalDerivedTensorProduct)
open scoped DualNumber

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Morphisms with `Rp_*𝒪 ≅ 𝒪` -/

section General

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [IsNoetherian X] [IsNoetherian Y] [Flat p] [IsProper p]

attribute [local instance] preservesFiniteLimits_modulesPullback_of_flat
  preservesFiniteColimits_modulesPullback

instance instCommShiftBoundedCoherentPullback : (boundedCoherentPullback p).CommShift ℤ :=
  inferInstanceAs (((boundedCoherentDerived X).lift ((boundedCoherentDerived Y).ι ⋙
    (Scheme.Modules.pullback p).mapDerivedCategory) _).CommShift ℤ)

instance : (boundedCoherentPullback p).IsTriangulated :=
  inferInstanceAs (((boundedCoherentDerived X).lift ((boundedCoherentDerived Y).ι ⋙
    (Scheme.Modules.pullback p).mapDerivedCategory) _).IsTriangulated)

/-- The adjunction `p^* ⊣ Rp_*` between the categories `Dᵇ_coh`, for `p` proper and flat. -/
def boundedCoherentPullbackAdjunction : boundedCoherentPullback p ⊣ pushforwardDbCoh p :=
  (derivedAdjunction p.toLRSHom.toShHom).restrictFullyFaithful
    (boundedCoherentDerived Y).fullyFaithfulι (boundedCoherentDerived X).fullyFaithfulι
    (boundedCoherentPullbackPullIso p) (Iso.refl _)

omit [AlgebraicGeometry.IsNoetherian Y] in
/-- An object of `Dᵇ_coh` has quasi-coherent cohomology. -/
theorem isDQCoh_of_boundedCoherentDerived {K : DerivedCategory Y.Modules}
    (hK : boundedCoherentDerived Y K) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) K := fun i ↦ by
  have : ((DerivedCategory.homologyFunctor Y.Modules i).obj K).IsCoherent := hK.2 i
  have h : ((DerivedCategory.homologyFunctor Y.Modules i).obj K).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_of_isCoherent _
  exact h

/-- The projection formula `Rp_*𝒪_X ⊗^L K ≅ Rp_*(𝒪_X ⊗^L Lp^*K)`, natural in `K ∈ Dᵇ_coh(Y)`. -/
def projectionFormulaUnitIso :
    (boundedCoherentDerived Y).ι ⋙ (derivedTensorProductFunctor Y.toRingedSpace.sheaf).obj
        ((derivedPushforward p.toLRSHom.toShHom).obj (singleUnit X.toRingedSpace)) ≅
      (boundedCoherentDerived Y).ι ⋙ derivedPullback p.toLRSHom.toShHom ⋙
        (derivedTensorProductFunctor X.toRingedSpace.sheaf).obj (singleUnit X.toRingedSpace) ⋙
          derivedPushforward p.toLRSHom.toShHom :=
  NatIso.ofComponents
    (fun K ↦
      have := isIso_projectionFormulaMap_singleUnit p K.obj
        (isDQCoh_of_boundedCoherentDerived K.property)
      asIso (projectionFormulaMap p.toLRSHom.toShHom (singleUnit X.toRingedSpace) K.obj))
    fun φ ↦ projectionFormulaMap_natural_right p.toLRSHom.toShHom _ φ.hom

/-- Let `p : X ⟶ Y` be a proper flat morphism of Noetherian schemes with `Rp_*𝒪_X ≅ 𝒪_Y`.  Then
`Rp_*p^* ≅ 𝟙` on `Dᵇ_coh(Y)`. -/
def pullbackPushforwardDbCohIso
    (e : (derivedPushforward p.toLRSHom.toShHom).obj (singleUnit X.toRingedSpace) ≅
      singleUnit Y.toRingedSpace) :
    boundedCoherentPullback p ⋙ pushforwardDbCoh p ≅ 𝟭 _ :=
  let unitIso (Z : Scheme.{u}) : (derivedTensorProductFunctor Z.toRingedSpace.sheaf).obj
      (singleUnit Z.toRingedSpace) ≅ 𝟭 _ :=
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitNatIso
      (AlgebraicGeometry.RingedSpace.toRingedSite Z.toRingedSpace)
      (canonicalDerivedTensorProduct Z.toRingedSpace.sheaf)
  ((boundedCoherentDerived Y).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerRight (boundedCoherentPullbackPullIso p).symm
        (derivedPushforward p.toLRSHom.toShHom) ≪≫
      Functor.isoWhiskerLeft ((boundedCoherentDerived Y).ι ⋙ derivedPullback p.toLRSHom.toShHom)
        (Functor.isoWhiskerRight (unitIso X).symm (derivedPushforward p.toLRSHom.toShHom)) ≪≫
      (projectionFormulaUnitIso p).symm ≪≫
      Functor.isoWhiskerLeft (boundedCoherentDerived Y).ι
        ((derivedTensorProductFunctor Y.toRingedSpace.sheaf).mapIso e ≪≫ unitIso Y))

/-- Let `p : X ⟶ Y` be a proper flat morphism of Noetherian schemes with `Rp_*𝒪_X ≅ 𝒪_Y`.  Then
`p^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(X)` is fully faithful. -/
theorem full_and_faithful_boundedCoherentPullback
    (e : (derivedPushforward p.toLRSHom.toShHom).obj (singleUnit X.toRingedSpace) ≅
      singleUnit Y.toRingedSpace) :
    (boundedCoherentPullback p).Full ∧ (boundedCoherentPullback p).Faithful :=
  let h := (boundedCoherentPullbackAdjunction p).fullyFaithfulLOfCompIsoId
    (pullbackPushforwardDbCohIso p e)
  ⟨h.full, h.faithful⟩

/-- The pullback along a morphism of schemes over `k` is `k`-linear. -/
theorem linear_boundedCoherentPullback {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))
    (g : X ⟶ Spec (.of k)) (hg : p ≫ f = g) :
    letI := modulesLinearOverField k f
    letI := modulesLinearOverField k g
    (boundedCoherentPullback p).Linear k := by
  let _ := modulesLinearOverField k f
  let _ := modulesLinearOverField k g
  have := linear_pushforwardDbCoh p f g hg
  exact leftAdjoint_linear_of_rightAdjoint_linear k (boundedCoherentPullbackAdjunction p)

end General

/-! ### Projective space over an affine scheme -/

section ProjectiveSpace

open DCAG.AlgebraicGeometry.ProjPolyChart DCAG.Duality.ProjCoeff RingedSpaceModuleAdjunction

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

/-- For `p : ℙⁿ_R ⟶ Spec R` the direct image `Rp_*𝒪` is isomorphic to `𝒪`: `p_*𝒪 = 𝒪`, and the
higher direct images of `𝒪` vanish. -/
theorem nonempty_derivedPushforwardModules_unit_iso :
    Nonempty ((derivedPushforward (projToSpecCoeff R n).toLRSHom.toShHom).obj
      (singleUnit (P R n).toRingedSpace) ≅ singleUnit (Spec (.of R)).toRingedSpace) := by
  have := SheafOfModules.isGrothendieckAbelianU (structureSheafRing (P R n).toRingedSpace)
  have : PreservesFiniteLimits (modulePushforward (unitStructPR R n)) :=
    have : PreservesLimitsOfSize.{0, 0} (modulePushforward (unitStructPR R n)) :=
      (modulePullbackPushforwardAdjunction (unitStructPR R n)).rightAdjoint_preservesLimits
    inferInstance
  let F := derivedPushforward (unitStructPR R n)
  let α := derivedPushforwardUnit (unitStructPR R n)
  let _ : F.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift F α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing (P R n).toRingedSpace))
      (ComplexShape.up ℤ)) ℤ
  have : F.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated (modulePushforward (unitStructPR R n)) F α
  have h : IsIso ((DCAG.DerivedFunctor.singleUnit (modulePushforward (unitStructPR R n)) F α).app
      (SheafOfModules.unit (structureSheafRing (P R n).toRingedSpace))) :=
    DCAG.DerivedFunctor.isIso_singleUnit_app (modulePushforward (unitStructPR R n)) F α
      (fun M ↦ DCAG.DerivedFunctor.isGE_totalRightDerived_obj
        (modulePushforward (unitStructPR R n)) ((DerivedCategory.singleFunctor _ 0).obj M) 0)
      (exists_quasiIso_isKInjective _) _
      fun q hq ↦ isZero_rightDerived_pushforward_unit R n q hq
  have h' := isIso_adjunction_unit_unit R n
  exact ⟨(asIso ((DCAG.DerivedFunctor.singleUnit (modulePushforward (unitStructPR R n)) F α).app
      (SheafOfModules.unit (structureSheafRing (P R n).toRingedSpace)))).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((modulePushforward (unitStructPR R n)).mapIso
        (modulePullbackObjUnitIso (unitStructPR R n)).symm ≪≫
          (asIso ((modulePullbackPushforwardAdjunction (unitStructPR R n)).unit.app _)).symm)⟩

/-- The projection `ℙⁿ_R ⟶ Spec R` is proper and smooth. -/
theorem isProper_and_smooth_projToSpecCoeff :
    IsProper (projToSpecCoeff R n) ∧ Smooth (projToSpecCoeff R n) := by
  have he : projToSpecCoeff R n = projCompare R n ≫
      (projectiveSpaceOver n (Spec (.of R)) ↘ Spec (.of R)) := by
    rw [← DCAG.ProjCoherentCohomologyFinite.projCompare_inv_comp_projToSpecCoeff R n]
    simp
  rw [he]
  exact ⟨inferInstance, inferInstance⟩

end ProjectiveSpace

/-! ### The dual numbers -/

section DualNumbers

open DCAG.AlgebraicGeometry.ProjPolyChart DCAG.Duality.ProjCoeff

variable (k : Type u) [Field k] (n : ℕ)

/-- Let `T = Spec k[ε]`, let `p : ℙⁿ_T ⟶ T` be the projection and `f : T ⟶ Spec k` the structure
morphism.  Then `f` and `p ≫ f` are proper, `ℙⁿ_T` is a local complete intersection, and
`p^* : Dᵇ_coh(T) ⥤ Dᵇ_coh(ℙⁿ_T)` is an exact fully faithful `k`-linear functor.  So `T` is a local
complete intersection by `isLocalCompleteIntersection_of_fullyFaithful` ([Lan26l, Corollary 1.4]).
-/
theorem boundedCoherentPullback_projectiveSpace_dualNumber :
    let p := projToSpecCoeff k[ε] n
    let f := dualNumberHom k
    ∃ (_ : IsProper p) (_ : IsProper (p ≫ f)) (_ : Flat p),
      haveI := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f
      haveI := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (p ≫ f)
      (P k[ε] n).IsLocalCompleteIntersection ∧ (boundedCoherentPullback p).Full ∧
        (boundedCoherentPullback p).Faithful ∧
        (letI := modulesLinearOverField k f
         letI := modulesLinearOverField k (p ≫ f)
         (boundedCoherentPullback p).Linear k) ∧
        (Spec (.of k[ε])).IsLocalCompleteIntersection := by
  intro p f
  obtain ⟨hp, hs⟩ := isProper_and_smooth_projToSpecCoeff k[ε] n
  have hpf : IsProper (p ≫ f) := inferInstance
  have hfl : Flat p := inferInstance
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (p ≫ f)
  have h₁ : (P k[ε] n).IsLocalCompleteIntersection :=
    (Scheme.isLocalCompleteIntersection_iff_syntomic k (p ≫ f)).2
      (MorphismProperty.comp_mem _ _ _ (syntomic_of_smooth p) (syntomic_specMap_dualNumber k))
  obtain ⟨e⟩ := nonempty_derivedPushforwardModules_unit_iso k[ε] n
  obtain ⟨h₂, h₃⟩ := full_and_faithful_boundedCoherentPullback p e
  have h₄ := linear_boundedCoherentPullback p f (p ≫ f) rfl
  exact ⟨hp, hpf, hfl, h₁, h₂, h₃, h₄, isLocalCompleteIntersection_of_fullyFaithful k f (p ≫ f)
    (boundedCoherentPullback p) h₄ h₁⟩

end DualNumbers

end DCAG.Examples
