/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatPerfection/NoetherianStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPerfection.FlatModuleTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.ConstructionsOfSchemes.CoherentAbelian.SchemeModules
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.EtaleSquare

/-!
# The derived direct image of a flat module over a Noetherian base

Let `S` be a Noetherian scheme, `f : X ⟶ S` a proper morphism and `ℱ` an `𝒪_X`-module of finite
presentation, flat over `S`. Then `Rf_*ℱ` is perfect.

## Main results

* `AlgebraicGeometry.isPerfect_derivedPushforwardModules_single_of_isNoetherian`: this statement.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.TorAmplitude
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_derivedPushforward_of_isProperOver_supp)
open DCAG.AlgebraicGeometry.PerfectProperDirectImage
  (locallyHasFiniteTorDimension_derivedPushforward_of_forall_affineOpen)

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- On a locally Noetherian scheme, the cohomology of a module of finite presentation, placed in
degree zero, is coherent. -/
private theorem isCoherent_homology_singleFunctor [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsFinitePresentation] (j : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules j).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)).IsCoherent := by
  obtain ⟨_, _⟩ :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation F
      inferInstance
  by_cases hj : j = 0
  · subst hj
    exact isCoherent_of_moduleIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app F).symm
      (DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType F)
  · refine DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero ?_
    rcases lt_or_gt_of_ne hj with h | h
    exacts [DerivedCategory.isZero_of_isGE (C := X.Modules) _ 0 j h,
      DerivedCategory.isZero_of_isLE (C := X.Modules) _ 0 j h]

/-- For `f` quasi-compact and quasi-separated and `F` quasi-coherent and flat over `S`, the complex
`Rf_*F` has locally finite Tor dimension. -/
private theorem locallyHasFiniteTorDimension_derivedPushforwardModules_single [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent]
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    LocallyHasFiniteTorDimension (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)) := by
  refine locallyHasFiniteTorDimension_derivedPushforward_of_forall_affineOpen f _ fun ⟨U, hU⟩ ↦ ?_
  have : IsAffine U.toScheme := hU
  have : CompactSpace (f ⁻¹ᵁ U).toScheme :=
    isCompact_iff_compactSpace.mp
      (QuasiCompact.isCompact_preimage (f := f) _ U.isOpen hU.isCompact)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ U).toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (f ∣_ U)
  have hqcV : (F.restrict (f ⁻¹ᵁ U).ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (f := (f ⁻¹ᵁ U).ι) F
  have hflV : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      (F.restrict (f ⁻¹ᵁ U).ι) :=
    (isFlatOver_iff_of_iso _
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app F)).2
      (isFlatOver_restrict_of_flatOnPreimage f F U fun x _ ↦ hF x)
  obtain ⟨a, b, hab⟩ := hasFiniteTorDimension_schemeDerivedPushforward_single_of_isFlatOver
    (f ∣_ U) _ hflV
  exact ⟨a, b, HasTorAmplitude.of_iso
    (X := S.toRingedSpace.restrict U.isOpenEmbedding) hab
    ((schemeDerivedPushforward (f ∣_ U)).mapIso
      (((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapDerivedCategorySingleFunctor
        0).app F))⟩

/-- Let `S` be a Noetherian scheme, `f : X ⟶ S` a proper morphism and `F` an `𝒪_X`-module of finite
presentation, flat over `S`. Then `Rf_*F` is a perfect object of `D(𝒪_S)`. -/
theorem isPerfect_derivedPushforwardModules_single_of_isNoetherian [IsNoetherian S] [IsProper f]
    (F : X.Modules) [F.IsFinitePresentation] (hF : IsFlatOver f.toLRSHom.toShHom F) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  obtain ⟨_, _⟩ :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation F
      inferInstance
  let E := (DerivedCategory.singleFunctor X.Modules 0).obj F
  have hproper : ∀ T : Closeds X, IsProperOver f T := fun T ↦ by
    change IsProper ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ f)
    infer_instance
  have hpc : RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) :=
    isPseudoCoherent_derivedPushforward_of_isProperOver_supp f E
      (isCoherent_homology_singleFunctor F) (fun _ ↦ hproper _)
      0 0 inferInstance inferInstance
  refine isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension
    (X := S.toRingedSpace) _
    hpc ?_
  exact locallyHasFiniteTorDimension_derivedPushforwardModules_single f F hF

end AlgebraicGeometry
