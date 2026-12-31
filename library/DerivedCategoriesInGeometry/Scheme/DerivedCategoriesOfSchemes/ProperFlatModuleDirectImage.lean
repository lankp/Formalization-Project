/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatModuleDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PointwiseBaseChangeIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPerfection.Descent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPerfection.NoetherianStage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatUntensoredBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.FlatOverModel
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# The derived direct image of a module flat over the base

Let `f : X ⟶ S` be a proper morphism of finite presentation and `ℱ` an `𝒪_X`-module of finite
presentation, flat over `S`. Then `Rf_*ℱ` is perfect and its formation commutes with base change.

## Main results

In the namespace `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic`:

* `nonempty_derivedPullback_derivedPushforward_singleFunctor_iso`: `Lg^*Rf_*ℱ ≅ Rf'_*(g')^*ℱ`, for
  `f` quasi-compact and quasi-separated.
* `isPerfect_derivedPushforward_singleFunctor_of_isProper`: `Rf_*ℱ` is perfect.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0A1H](https://stacks.math.columbia.edu/tag/0A1H)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 09UA](https://stacks.math.columbia.edu/tag/09UA)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)
open DCAG.Cohomology.DerivedPullbackTensor (derivedPullbackNatTrans pullbackComplex)
open AlgebraicGeometry.ProperFlatBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

/-- Let `X' = X ×_S S'` be a Cartesian square of schemes with `f : X ⟶ S` quasi-compact and
quasi-separated, and `F` a quasi-coherent `𝒪_X`-module flat over `S`. Then `Lg^*Rf_*F ≅
Rf'_*(g')^*F`. -/
theorem nonempty_derivedPullback_derivedPushforward_singleFunctor_iso {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (hsq : IsPullback g' f' f g)
    [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) (hFq : F.IsQuasicoherent)
    (hFflat : IsFlatOver f.toLRSHom.toShHom F) :
    Nonempty ((derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj F)) ≅
      (derivedPushforward f'.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback g').obj F))) :=
  have := hFq
  have h : IsIso (derivedBaseChangeComp f g f' g' hsq.w
      (DerivedCategory.Q.obj (singleDegreeComplex F))
      (DerivedCategory.Q.obj ((pullbackComplex g'.toLRSHom.toShHom).obj (singleDegreeComplex F)))
      ((derivedPullbackNatTrans g'.toLRSHom.toShHom).app (singleDegreeComplex F))) :=
    isIso_derivedBaseChangeComp_of_pointwiseBaseChange hsq _ _ _
    (isQuasicoherent_homology_of_iso
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app F).symm
      (isQuasicoherent_homology_singleFunctor F hFq))
    (isQuasicoherent_homology_of_iso (pullbackComplexSingleIso g' F)
      (isQuasicoherent_homology_singleFunctor _
        (AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g' F)))
    (fun x' n ↦ isIso_baseChangeCohomologyMap_derivedPullbackNatTrans_of_isFlatOver hsq hsq.w
      (singleDegreeComplex F) ⟨0, inferInstance⟩ (isFlatOver_singleDegreeComplex f F hFflat) x' n)
  ⟨(derivedPullback g.toLRSHom.toShHom).mapIso ((derivedPushforward f.toLRSHom.toShHom).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app F)) ≪≫
    @asIso _ _ _ _ _ h ≪≫
    (derivedPushforward f'.toLRSHom.toShHom).mapIso (pullbackComplexSingleIso g' F)⟩

/-- Let `V` be an affine scheme, `f : X ⟶ V` a proper morphism of finite presentation and `F` an
`𝒪_X`-module of finite presentation, flat over `V`. Then `Rf_*F` is perfect. -/
theorem isPerfect_derivedPushforward_singleFunctor_of_isAffine
    {X V : Scheme.{u}} [IsAffine V] (f : X ⟶ V)
    (hfp : FinitePresentation f) [IsProper f] (F : X.Modules) [F.IsFinitePresentation]
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toRingedSpace)
      ((derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj F)) := by
  obtain ⟨T, X₀, _, g, f₀, g', F₀, hprop, hfp₀, hF₀, hfl₀, hsq, ⟨eF⟩⟩ :=
    ProperFlatPerfection.exists_noetherianModel f hfp F hF
  have := hF₀
  obtain ⟨ebc⟩ := nonempty_derivedPullback_derivedPushforward_singleFunctor_iso hsq F₀
    (SheafOfModules.isQuasicoherent_of_isFinitePresentation F₀) hfl₀
  have h₀ : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := T.toRingedSpace)
      ((derivedPushforward f₀.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X₀.Modules 0).obj F₀)) :=
    isPerfect_derivedPushforwardModules_single_of_isNoetherian f₀ F₀ hfl₀
  have h₁ := RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback g.toLRSHom.toShHom _ h₀
  have e₂ : (derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj ((Scheme.Modules.pullback g').obj F₀)) ≅
      (derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj F) :=
    (derivedPushforward f.toLRSHom.toShHom).mapIso
      ((DerivedCategory.singleFunctor X.Modules 0).mapIso eF.symm)
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1} (ebc ≪≫ e₂) h₁

/-- Let `f : X ⟶ S` be a proper morphism of finite presentation and `F` an `𝒪_X`-module of finite
presentation, flat over `S`. Then `Rf_*F` is perfect. -/
theorem isPerfect_derivedPushforward_singleFunctor_of_isProper
    {X S : Scheme.{u}} (f : X ⟶ S) (hfp : FinitePresentation f) (hprop : IsProper f)
    (F : X.Modules) (hFfp : F.IsFinitePresentation) (hFflat : IsFlatOver f.toLRSHom.toShHom F) :
    RingedSpace.IsPerfect.{u, u + 1} (X := S.toRingedSpace)
      ((derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj F)) := by
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect.{u, u + 1} _
    fun s ↦ ?_
  obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  refine ⟨V, hsV, ?_⟩
  have : IsAffine V.toScheme := hV
  have := hFfp
  have hfpV : FinitePresentation (f ∣_ V) :=
    FinitePresentation.of_isPullback (isPullback_morphismRestrict f V).flip hfp
  have : IsProper (f ∣_ V) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (isPullback_morphismRestrict f V).flip hprop
  have : (F.restrict (f ⁻¹ᵁ V).ι).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_restrict (f ⁻¹ᵁ V).ι F
  have : F.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation F
      hFfp).1
  have hflV : IsFlatOver (f ∣_ V).toLRSHom.toShHom (F.restrict (f ⁻¹ᵁ V).ι) :=
    (isFlatOver_iff_of_iso _
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι).app F)).2
      (isFlatOver_restrict_of_flatOnPreimage f F V fun x _ ↦ hFflat x)
  have hV' := isPerfect_derivedPushforward_singleFunctor_of_isAffine (f ∣_ V)
    hfpV (F.restrict (f ⁻¹ᵁ V).ι) hflV
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor S V).app _).symm ?_
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((schemeDerivedPushforwardRestrictOpensIso f V _).symm) ?_
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((schemeDerivedPushforward (f ∣_ V)).mapIso
      (((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).mapDerivedCategorySingleFunctor 0).app
        F).symm) hV'

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
