/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/AffineBaseChangeFiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.AffineSchemeTorDimensionAmplitude
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChange
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowTensor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler

/-!
# Affine base change of the twisted inverse image along finite Tor dimension

For a cartesian square of schemes with `g : Y' ⟶ Y` a morphism of affine schemes of finite Tor
dimension, `f : X ⟶ Y` proper, `Y` Noetherian and `f`, `g` Tor independent, the base change map
`L(g')^*a(K) ⟶ a'(Lg^*K)` ([Stacks, Tag 0AA6]) is invertible for every `K ∈ D⁺_QCoh(𝒪_Y)`
([Stacks, Tag 0AA8], part (3)).

## Main results

* `DCAG.Duality.exists_hasTorAmplitude_derivedPushforward_structureSheaf`: `Rg_*𝒪_{Y'}` has bounded
  Tor amplitude.
* `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_of_finiteTorDimension`: the base change
  map is invertible.

## References

* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0AA8](https://stacks.math.columbia.edu/tag/0AA8)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Cohomology.TorAmplitude (hasTorAmplitude_iff_exists_flat_representative)

universe u

namespace DCAG.Duality

/-! ### Tor amplitude -/

section Model

variable {X : Scheme.{u}}

/-- An object of `D(𝒪_X)` of Tor amplitude in `[a, b]` for the standard derived category has Tor
amplitude in `[a, b]` for the locally small one.  See also [Stacks, Tag 08CI]. -/
theorem hasTorAmplitude_of_hasTorAmplitude_standard (E : DerivedCategory X.Modules) (a b : ℤ)
    (h : @DCAG.Cohomology.TorAmplitude.HasTorAmplitude X.toRingedSpace
      (PerfectApproximation.standardModel X) E a b) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X.toRingedSpace E a b := by
  obtain ⟨K, hK, hz, ⟨e⟩⟩ :=
    (@hasTorAmplitude_iff_exists_flat_representative X.toRingedSpace
      (PerfectApproximation.standardModel X) E a b).1 h
  exact (hasTorAmplitude_iff_exists_flat_representative E a b).2
    ⟨K, hK, hz, ⟨(DCAG.DerivedModel.schemeModulesComparison X).functor.mapIso e⟩⟩

/-- If `J ∈ D_QCoh(𝒪_X)` has Tor amplitude in `[a, b]` and `E ∈ D_QCoh(𝒪_X)` is in degrees `≥ m`,
then `J ⊗ᴸ E` is in degrees `≥ m + a`. -/
theorem quasiCoherentIsGE_tensor_of_hasTorAmplitude (J : quasiCoherentDerivedCategory X) (a b : ℤ)
    (hJ : DCAG.Cohomology.TorAmplitude.HasTorAmplitude X.toRingedSpace J.obj a b)
    (m : ℤ) (E : quasiCoherentDerivedCategory X) (hE : QuasiCoherentIsGE m E) :
    QuasiCoherentIsGE (m + a) (J ⊗ E) := by
  have h := DCAG.SheafOfModules.DerivedTensorProduct.isGE_tensor_of_hasTorAmplitudeGE
    (DCAG.Cohomology.TorAmplitude.derTensorSite X.toRingedSpace) J.obj E.obj a m
    hJ.hasTorAmplitudeGE hE
  change (((@curriedTensor (DerivedCategory X.Modules) _
    (Scheme.Modules.canonicalDerivedMonoidal X)).obj J.obj).obj E.obj).IsGE (m + a)
  rw [curriedTensor_canonicalDerivedMonoidal_eq, add_comm]
  exact h

end Model

/-! ### The Tor amplitude of `Rg_*𝒪_{Y'}` -/

section PushforwardStructureSheaf

variable {Y' Y : Scheme.{u}} [IsAffine Y'] [IsAffine Y] (g : Y' ⟶ Y)

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The structure sheaf in degree zero has finite Tor dimension. -/
private theorem hasFiniteTorDimension_single_unit (X : Scheme.{u}) :
    DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension X.toRingedSpace
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} X.ringCatSheaf) 0).obj
        (SheafOfModules.unit X.ringCatSheaf)) := by
  refine ⟨0, 0, (hasTorAmplitude_iff_exists_flat_representative
    (X := X.toRingedSpace) _ 0 0).2
    ⟨(CochainComplex.singleFunctor _ 0).obj (SheafOfModules.unit X.ringCatSheaf),
      fun i ↦ ?_, fun i hi ↦ ?_, ⟨?_⟩⟩⟩
  · by_cases h : i = 0
    · subst h
      exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso X.toRingedSpace.sheaf
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm
        (DCAG.SheafOfModules.isFlat_unit X.toRingedSpace.sheaf)
    · exact DCAG.SheafOfModules.isFlat_of_isZero X.toRingedSpace.sheaf
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i h)
  · refine HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i ?_
    rintro rfl
    exact hi ⟨le_rfl, le_rfl⟩
  · exact ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

/-- The structure sheaf in degree zero has quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_single_unit (X : Scheme.{u}) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} X.ringCatSheaf) 0).obj
        (SheafOfModules.unit X.ringCatSheaf))).IsQuasicoherent := by
  have hGE (M : X.Modules) : ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsGE 0 :=
    inferInstance
  have hLE (M : X.Modules) : ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsLE 0 :=
    inferInstance
  let E := (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)
  have : E.IsGE 0 := hGE _
  have : E.IsLE 0 := hLE _
  rcases lt_trichotomy i 0 with h | rfl | h
  · exact AlgebraicGeometry.isQuasicoherent_of_isZero X _
      (DerivedCategory.isZero_of_isGE (C := X.Modules) E 0 i h)
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app _).symm
      (inferInstance : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent)
  · exact AlgebraicGeometry.isQuasicoherent_of_isZero X _
      (DerivedCategory.isZero_of_isLE (C := X.Modules) E 0 i h)

/-- For the standard derived category, `g_*𝒪_{Y'}` in degree zero has finite Tor dimension if the
ring map `Γ(Y, ⊤) ⟶ Γ(Y', ⊤)` has. -/
theorem hasFiniteTorDimension_single_pushforward_structureSheaf_standard
    (hg : HasFiniteTorDimensionRingHom g.appTop.hom) :
    DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension Y.toRingedSpace
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} Y.ringCatSheaf) 0).obj
        ((pushforwardSheafOfModules g).obj (SheafOfModules.unit Y'.ringCatSheaf))) := by
  have happ : g.appLE ⊤ ⊤ (by simp) = g.appTop := Scheme.Hom.appLE_eq_app g
  have hφ : let : Algebra Γ(Y, ⊤) Γ(Y', ⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
      ∃ c d : ℤ, DCAG.TorAmplitude.HasTorAmplitudeCanonical Γ(Y, ⊤)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(Y, ⊤)) 0).obj
          ((ModuleCat.restrictScalars (algebraMap Γ(Y, ⊤) Γ(Y', ⊤))).obj
            (ModuleCat.of Γ(Y', ⊤) Γ(Y', ⊤)))) c d := by
    rw [happ]
    exact hg
  obtain ⟨a, b, hab⟩ :=
    hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_of_torAmplitude g hφ _
      (isQuasicoherent_homology_single_unit Y') (hasFiniteTorDimension_single_unit Y')
  exact ⟨a, b, DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso
    (X := Y.toRingedSpace) hab
    (DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardStructureSheafIso g)⟩

end Standard

/-- **`Rg_*𝒪_{Y'}` has bounded Tor amplitude** if `g` is a morphism of affine schemes and `Γ(Y', ⊤)`
has finite Tor dimension over `Γ(Y, ⊤)`. -/
theorem exists_hasTorAmplitude_derivedPushforward_structureSheaf
    (hg : HasFiniteTorDimensionRingHom g.appTop.hom) :
    ∃ a b : ℤ, DCAG.Cohomology.TorAmplitude.HasTorAmplitude Y.toRingedSpace
      ((derivedPushforward g).obj (DerivedPushforward.derivedStructureSheaf Y').obj) a b := by
  obtain ⟨a, b, h⟩ := hasFiniteTorDimension_single_pushforward_structureSheaf_standard g hg
  exact ⟨a, b, DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso (X := Y.toRingedSpace)
    (hasTorAmplitude_of_hasTorAmplitude_standard _ a b h)
    (DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardStructureSheafIso.{u}
      g).symm⟩

end PushforwardStructureSheaf

/-! ### Affine base change of finite Tor dimension -/

section BaseChange

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
  {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- **Affine base change of finite Tor dimension** ([Stacks, Tag 0AA8], part (3)).  For a cartesian
square with `g : Y' ⟶ Y` a morphism of affine schemes of finite Tor dimension, `f : X ⟶ Y` proper,
`Y` Noetherian and `f`, `g` Tor independent, the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)`
([Stacks, Tag 0AA6]) is invertible for every `K ∈ D⁺_QCoh(𝒪_Y)`.  That `g` has finite Tor dimension
means that `Γ(Y', ⊤)` has finite Tor dimension over `Γ(Y, ⊤)`. -/
@[stacks 0AA8 "part (3)"]
theorem isIso_twistedInverseImageBaseChangeMap_app_of_finiteTorDimension
    (sq : IsPullback g' f' f g) [IsAffine Y] [IsAffine Y'] [IsProper f] [IsNoetherian Y]
    (hTor : TorIndependent f g) (hg : HasFiniteTorDimensionRingHom g.appTop.hom)
    (K : quasiCoherentDerivedCategory Y) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
    IsIso ((twistedInverseImageBaseChangeMap g' f' f g
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
      sq).app K) := by
  refine isIso_twistedInverseImageBaseChangeMap_app_of_isIso_compareWithPullbackTensor sq
    hTor K ?_
  rw [compareWithPullbackTensor_eq_comparisonMap f _ _ (fun _ _ ↦ rfl),
    tensorUnit_quasiCoherentDerivedCategory]
  obtain ⟨b, hb⟩ := hK
  obtain ⟨a, a', ha⟩ := exists_hasTorAmplitude_derivedPushforward_structureSheaf g hg
  have := isIso_comparisonMap_of_isGE f _ K a b
    (quasiCoherentIsGE_tensor_of_hasTorAmplitude
      ((quasiCoherentDerivedPushforward g
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj
        (DerivedPushforward.derivedStructureSheaf Y')) a a' ha)
    ((DerivedCategory.isGE_iff _ _).2 hb)
  infer_instance

end BaseChange

end DCAG.Duality

end
