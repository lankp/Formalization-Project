/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/Restriction.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/BoundedBelowRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one; a proof for the
tor-amplitude in `[a, ∞)` through the cokernel; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits

/-!
# Tor-amplitude of the restriction to an object

Let `(C, O)` be a ringed site and `E` an object of `D(O)` with tor-amplitude in `[a, b]`, or in
`[a, ∞)`. Then `E|_U` has it too, for every object `U` of `C`.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_derivedRestriction`
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeGE_derivedRestriction`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

variable [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [hSliceDerived : ∀ U : X.C,
    HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} (X.over U))]

attribute [local instance] RingedSite.sliceHasDerivedCategory sliceDerived

variable [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [∀ U : X.C, (sheafTensor.{u, u, u, u, u} (X.over U).O).Additive]
  [∀ (U : X.C) M,
    ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj M).Additive]
  [∀ (U : X.C) (K L : CochainComplex (RingedSite.Modules.{u, u, u} (X.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (sheafTensor (X.over U).O) (ComplexShape.up ℤ)]

attribute [local instance] sliceTensorAdditive sliceTensorObjAdditive sliceHasMapBifunctor

/-- If `E` has tor-amplitude in `[a, b]`, then so has `E|_U`. -/
theorem hasTorAmplitude_derivedRestriction (T : DerivedTensorProduct.{u, u, u, d} X) (U : X.C)
    (T' : DerivedTensorProduct.{u, u, u, d} (X.over U))
    (E : RingedSite.DerivedModules.{u, u, u, d} X) (a b : ℤ) (hamp : HasTorAmplitude T E a b) :
    HasTorAmplitude T' ((RingedSite.derivedRestriction.{u, u, u, d} X U).obj E) a b := by
  obtain ⟨K, hflat, hzero, ⟨e⟩⟩ := exists_flatRepresentative_of_hasTorAmplitude T E a b hamp
  let F := SheafOfModules.overFunctor.{u} (ringSheaf X.O) U
  exact hasTorAmplitude_of_flatRepresentative T' _ a b (X.restrictComplex K U)
    (fun i ↦ FlatRestriction.isFlat_over X U (K.X i) (hflat i))
      (fun i hi ↦ F.map_isZero (hzero i hi))
    ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e)

variable [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

omit [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- If `E` has tor-amplitude in `[a, ∞)`, then so has `E|_U`. -/
theorem hasTorAmplitudeGE_derivedRestriction (T : DerivedTensorProduct.{u, u, u, d} X) (U : X.C)
    (T' : DerivedTensorProduct.{u, u, u, d} (X.over U))
    (E : RingedSite.DerivedModules.{u, u, u, d} X) (a : ℤ) (hamp : HasTorAmplitudeGE T E a) :
    HasTorAmplitudeGE T' ((RingedSite.derivedRestriction.{u, u, u, d} X U).obj E) a := by
  obtain ⟨P, p, hPK, hP, _, -, hPU⟩ := KFlatRestriction.exists_kFlatResolution_restriction_forall
      X.O
    (DerivedCategory.Q.objPreimage E)
  let e : DerivedCategory.Q.obj P ≅ E :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso E
  have hPE := hamp.of_iso e
  have hge : P.IsGE a :=
    (DerivedCategory.isGE_Q_obj_iff P a).1 (isGE_of_hasTorAmplitudeGE T _ a hPE)
  let F := SheafOfModules.overFunctor.{u} (ringSheaf X.O) U
  let PU : CochainComplex (RingedSite.Modules.{u, u, u} (X.over U)) ℤ := X.restrictComplex P U
  have : PU.IsGE a := (CochainComplex.isGE_iff _ _).2 fun i hi ↦
    ((CochainComplex.isGE_iff _ _).1 hge i hi).map F
  have hc : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := (X.over U).O)
      (cokernel (PU.d (a - 1) a)) :=
    FlatRetract.isFlat_of_iso (X.over U).O (PreservesCokernel.iso F (P.d (a - 1) a))
      (FlatRestriction.isFlat_over X U _ (isFlat_cokernel_of_hasTorAmplitudeGE T P a hPK hP hPE))
  exact (hasTorAmplitudeGE_of_isFlat_cokernel (P := PU)
    (fun i ↦ FlatRestriction.isFlat_over X U _ (hP i)) hc T' (hPU U)).of_iso
      (F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app P)

end DCAG.SheafOfModules.DerivedTensorProduct

end
