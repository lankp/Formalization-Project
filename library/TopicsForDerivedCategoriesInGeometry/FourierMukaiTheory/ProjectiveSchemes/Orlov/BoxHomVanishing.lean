/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleVanishingOnClosedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLeray
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOfTheRingedSite
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDegreeZeroDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentCompactDualizable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CohomologyGapSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DiagonalCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ShiftSumsVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplexFunctor
public import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeCriteria
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualCanonicalPairing
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedAmplitude
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.DerivedCategories.BoundedWindows
public import Preliminaries.DerivedCategories.CompactObjects.ClassicalGenerator
public import Preliminaries.DerivedCategories.DerivedCategory.KGroup
public import Preliminaries.DerivedCategories.Resolution.ProjectiveDimensionTruncation
public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafFunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import Preliminaries.Topology.Dimension.CoheightClosedSubset
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SymGenSections
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PushforwardUnit
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.Bundle
public import SchemeTheory.ChowHomologyAndChernClasses.RegularImmersion
public import SchemeTheory.CohomologyOfSchemes.AffineCover.Basic
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.ConstructionsOfSchemes.GlobalSectionsOverField.SpecFieldFiniteSums
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafFromAffineFamily
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineRestrictTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.ConstructionsOfSchemes.Stalk
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Descent.TrivialModulePullback
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeNeighbourhood
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.PropertiesOfSchemes.ReducedFiniteLocallyFree
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple

/-!
# No negative `Ext` between external products over a proper scheme

Let `k` be a field, `X` a proper `k`-scheme and `Y` a `k`-scheme. For finite locally free
`𝒪_X`-modules `ℰ`, `ℰ'` and objects `B`, `B'` of `D(𝒪_Y)` with `B'` quasi-coherent, if
`Hom(B[s], B') = 0` for all `s > 0`, then `Hom((ℰ ⊠ B)[t], ℰ' ⊠ B') = 0` for all `t > 0`.

AxiomMath's `AlgebraicGeometry.subsingleton_hom_shift_derivedBox` is the case of a smooth `X`.

This is the part of [Bal09, Lemma 7.5] which the construction of kernels uses, the vanishing; the
decomposition of the groups of morphisms between external products in that lemma is not proved here.

## Main results

* `AlgebraicGeometry.subsingleton_hom_derivedBox_of_kernelIntegralTransform`: duality and
  adjunction for morphisms out of an external product.
* `AlgebraicGeometry.subsingleton_hom_shift_derivedBox_of_isProper`: the vanishing.

## References

* [Bal09, Lemma 7.5 (the vanishing) and Remark 7.6]
* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.PerfectComplexes (IsPerfect)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- **Morphisms out of an external product.** For a perfect `E` on `X`, with dual `E^∨`, the group
`Hom(E ⊠ B, T)` vanishes as soon as `Hom(B, R pr_{2,*}(L pr_1^*E^∨ ⊗ T))` does. -/
theorem subsingleton_hom_derivedBox_of_kernelIntegralTransform (E : DerivedCategory X.Modules)
    (hE : IsPerfect (X := X.toRingedSpace) E) (B : DerivedCategory Y.Modules)
    (T : DerivedCategory (pullback f g).Modules)
    (h : Subsingleton (B ⟶ (kernelIntegralTransform f g
      (DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf E)).obj T)) :
    Subsingleton (derivedBox f g E B ⟶ T) := by
  let D := DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf E
  let V := (fourierMukaiPullback f g).obj E
  have hV := DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect
    (pullback f g).toRingedSpace V
    (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback _ E hE)
  have h₁ : Subsingleton ((dpull (pullback.snd f g)).obj B ⟶
      ((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj
        ((fourierMukaiPullback f g).obj D)).obj T) :=
    @Equiv.subsingleton _ _
      ((derivedAdjunction (pullback.snd f g).toLRSHom.toShHom).homEquiv _ _) h
  have e : (fourierMukaiPullback f g).obj D ≅
      DCAG.SheafOfModules.derivedDual (pullback f g).toRingedSpace.sheaf V :=
    DCAG.SheafOfModules.derivedPullbackDerivedDualIso (pullback.fst f g).toLRSHom.toShHom E
      (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X.toRingedSpace E hE)
      hV
  have h₂ := @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl _)
    (((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).mapIso e).app T)).symm h₁
  exact @Equiv.subsingleton _ _ (DCAG.SheafOfModules.derivedTensorLeftHomEquiv
    (pullback f g).toRingedSpace.sheaf V hV _ _) h₂

/-- The external product commutes with the shifts in the second factor. -/
noncomputable def derivedBoxShiftIso (E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules)
    (t : ℤ) : (derivedBox f g E B)⟦t⟧ ≅ derivedBox f g E (B⟦t⟧) :=
  let V := (fourierMukaiPullback f g).obj E
  let _ := (canonicalDerivedTensorProduct (pullback f g).toRingedSpace.sheaf).commShift_right V
  (((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj V).commShiftIso
      t).symm.app _ ≪≫
    ((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj V).mapIso
      (((dpull (pullback.snd f g)).commShiftIso t).symm.app B)

/-- The derived dual of a finite locally free module is perfect. -/
theorem isPerfect_derivedDual_singleFunctor (E : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E) :
    IsPerfect (X := X.toRingedSpace) (DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)) :=
  DCAG.Cohomology.PerfectComplexes.isPerfect_of_ringedSite X.toRingedSpace _
    (DCAG.SheafOfModules.isPerfect_derivedDual X.toRingedSpace.sheaf _
      (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X.toRingedSpace _
        (isPerfect_singleFunctor_of_isFiniteLocallyFree X E hE)))

variable [IsProper f]

/-- For finite locally free modules `ℰ` and `ℰ'` on a proper `k`-scheme `X` with structure morphism
`f`, the complex `Rf_*(ℰ^∨ ⊗ ℰ')` is built from the shifts `𝒪[-p]` with `0 ≤ p ≤ b`, for some
`b`, by finite sums and direct summands. -/
theorem exists_specFieldSums_dpush_derivedDual (E E' : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
    (hE' : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E') :
    ∃ b : ℤ, specFieldSums k 0 b ((dpush f).obj
      (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj
        (DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf
          ((DerivedCategory.singleFunctor X.Modules 0).obj E))).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj E'))) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let E₀ := (DerivedCategory.singleFunctor X.Modules 0).obj E
  let D := DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf E₀
  let P := ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj D).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj E')
  have hD : IsPerfect (X := X.toRingedSpace) D := isPerfect_derivedDual_singleFunctor E hE
  have hP : IsPerfect (X := X.toRingedSpace) P :=
    isPerfect_dtenR D _ hD (isPerfect_singleFunctor_of_isFiniteLocallyFree X E' hE')
  obtain ⟨hWcoh, -, b, -, hWb⟩ :=
    DCAG.AlgebraicGeometry.PerfectProperDirectImage.isCoherent_homology_and_bounds_of_isPerfect
      (𝟙 (Spec (.of k))) ((dpush f).obj P) (isPerfect_dpush_of_perfect_of_isProper f P hP)
  have : ((dpush f).obj P).IsGE 0 :=
    DCAG.AlgebraicGeometry.ProperSupportCoherent.isGE_derivedPushforward f P 0
      (isGE_dtenR_single_of_isFlat D (isGE_derivedDual_single E) E'
        (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree E' hE'))
  have : ((dpush f).obj P).IsLE (max b 0) :=
    DerivedCategory.TStructure.t.isLE_of_le _ b _ (le_max_left _ _)
  exact ⟨max b 0, specFieldSums_of_isGE_of_isLE _ 0 _ (le_max_right _ _) hWcoh⟩

/-- **No negative `Ext` between external products.** For finite locally free `ℰ`, `ℰ'` on a proper
`k`-scheme `X` and objects `B`, `B'` of `D(𝒪_Y)` with `B'` quasi-coherent and `Hom(B[s], B') = 0`
for `s > 0`, every morphism `(ℰ ⊠ B)[t] ⟶ ℰ' ⊠ B'` with `t > 0` is zero. AxiomMath's
`AlgebraicGeometry.subsingleton_hom_shift_derivedBox` is the case of a smooth `X`. -/
theorem subsingleton_hom_shift_derivedBox_of_isProper (E E' : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
    (hE' : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E')
    (B B' : DerivedCategory Y.Modules) (hB' : IsQCohAll B')
    (hvan : ∀ s : ℤ, 0 < s → Subsingleton (B⟦s⟧ ⟶ B')) (t : ℤ) (ht : 0 < t) :
    Subsingleton ((derivedBox f g ((DerivedCategory.singleFunctor X.Modules 0).obj E) B)⟦t⟧ ⟶
      derivedBox f g ((DerivedCategory.singleFunctor X.Modules 0).obj E') B') := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨b, hW⟩ := exists_specFieldSums_dpush_derivedDual f E E' hE hE'
  have h₀ := subsingleton_hom_of_shiftSums (B⟦t⟧) B' 0 b (fun p hp _ ↦ by
    have := hvan (t + p) (by lia)
    exact @Equiv.subsingleton _ _ (Iso.homCongr ((shiftFunctorAdd' (DerivedCategory Y.Modules) t p
      (t + p) rfl).app B) (Iso.refl B')).symm ‹_›) (pullbackTwist_mem_shiftSums g B' hW)
  have h₁ := isIso_boxTransformMap f g _ _ B'
    (isQCohAll_of_isPerfect (isPerfect_derivedDual_singleFunctor E hE))
    (isQCohAll_of_isPerfect (isPerfect_singleFunctor_of_isFiniteLocallyFree X E' hE')) hB'
  have h₂ := @Equiv.subsingleton _ _
    (Iso.homCongr (Iso.refl (B⟦t⟧)) (@asIso _ _ _ _ _ h₁)).symm h₀
  exact @Equiv.subsingleton _ _ (Iso.homCongr (derivedBoxShiftIso f g _ B t) (Iso.refl _))
    (subsingleton_hom_derivedBox_of_kernelIntegralTransform f g _
      (isPerfect_singleFunctor_of_isFiniteLocallyFree X E hE) _ _ h₂)

end AlgebraicGeometry
