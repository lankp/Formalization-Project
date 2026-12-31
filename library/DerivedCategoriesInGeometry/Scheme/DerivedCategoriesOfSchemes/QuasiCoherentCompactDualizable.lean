/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentCompactDualizable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CompactPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.PerfectDirectImageLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStepReduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentPushforwardLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidal
public import Preliminaries.Categories.Monoidal.ReseatExactPairing
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategoryModelComparison
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Compact objects of `D_QCoh(𝒪_X)` are dualizable

Let `X` be a quasi-compact and quasi-separated scheme.  Every compact object of `D_QCoh(𝒪_X)` has a
right dual for the derived tensor product.

## Main results

* `DCAG.Duality.isPerfect_modelEquiv_functor_obj_iff`: perfect complexes are the same at two models
  of the derived category.
* `DCAG.Duality.nonempty_hasRightDual_of_isCompactObject`: compact objects have right duals.

## References

* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory DCAG.DerivedModel
open DCAG.Perfect (derivedEquivalence)

universe w w' u

namespace DCAG.Duality

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

/-- The equivalence of two models of `D(𝒪_X)` preserves and reflects perfect complexes. -/
theorem isPerfect_modelEquiv_functor_obj_iff (X : RingedSpace.{u, u})
    (h₁ : HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X))
    (h₂ : HasDerivedCategory.{w'} (StrictlyPerfect.OXMod.{u, u} X))
    (E : @DerivedCategory _ _ _ h₁) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect X h₂ ((derivedEquivalence h₁ h₂).functor.obj E) ↔
      @DCAG.Cohomology.PerfectComplexes.IsPerfect X h₁ E := by
  let K := (@DerivedCategory.Q _ _ _ h₁).objPreimage E
  let eK : (@DerivedCategory.Q _ _ _ h₁).obj K ≅ E :=
    (@DerivedCategory.Q _ _ _ h₁).objObjPreimageIso E
  let e₂ : (derivedEquivalence h₁ h₂).functor.obj E ≅ (@DerivedCategory.Q _ _ _ h₂).obj K :=
    (derivedEquivalence h₁ h₂).functor.mapIso eK.symm ≪≫ (modelCompQIso h₁ h₂).app K
  exact ⟨fun h ↦ @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso X h₁ _ _ eK
      (DCAG.Cohomology.PerfectComplexes.isPerfect_Q_transfer h₂ h₁ K
        (@DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso X h₂ _ _ e₂ h)),
    fun h ↦ @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso X h₂ _ _ e₂.symm
      (DCAG.Cohomology.PerfectComplexes.isPerfect_Q_transfer h₁ h₂ K
        (@DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso X h₁ _ _ eK.symm h))⟩

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- A perfect complex in the standard derived category has a left dual, and this is perfect.  See
[Stacks, Tags 0FPC, 08DQ]. -/
theorem exists_isPerfect_exactPairing_derivedMonoidal (X : RingedSpace.{u, u})
    (K : DerivedCategory (DCAG.SheafOfModules.StructureSheafModules X.sheaf))
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) K) :
    ∃ D : DerivedCategory (DCAG.SheafOfModules.StructureSheafModules X.sheaf),
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) D ∧
        Nonempty (@ExactPairing _ _
          (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) K D) :=
  ⟨DCAG.SheafOfModules.derivedDual X.sheaf K,
    DCAG.SheafOfModules.isPerfect_derivedDual_of_isPerfectSpace X K hK,
    ⟨@MonoidalCategory.exactPairingOfReseat _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) _ _
      (DCAG.SheafOfModules.derivedTensorMonoidalIso X.sheaf)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf) K _
      (DCAG.SheafOfModules.exactPairingDerivedDual X.sheaf K
        (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X K hK))⟩⟩

end Standard

/-- A perfect complex on a scheme `Y`, at the locally small derived category, has a perfect left
dual for the derived tensor product. -/
private theorem exists_isPerfect_exactPairing_canonicalDerivedMonoidal (Y : Scheme.{u})
    (K : @DerivedCategory Y.Modules _ _ (Scheme.Modules.hasDerivedCategory Y))
    (hK : @DCAG.Cohomology.PerfectComplexes.IsPerfect Y.toRingedSpace
      (Scheme.Modules.hasDerivedCategory Y) K) :
    letI := Scheme.Modules.canonicalDerivedMonoidal Y
    ∃ D : DerivedCategory Y.Modules,
      @DCAG.Cohomology.PerfectComplexes.IsPerfect Y.toRingedSpace
        (Scheme.Modules.hasDerivedCategory Y) D ∧ Nonempty (ExactPairing K D) := by
  let hstd := HasDerivedCategory.standard Y.Modules
  let hls := Scheme.Modules.hasDerivedCategory Y
  let M := derivedEquivalence hstd hls
  let Kstd : @DerivedCategory Y.Modules _ _ hstd := M.inverse.obj K
  have hKstd : @DCAG.Cohomology.PerfectComplexes.IsPerfect Y.toRingedSpace hstd Kstd :=
    (isPerfect_modelEquiv_functor_obj_iff Y.toRingedSpace hstd hls Kstd).1
      (@DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso Y.toRingedSpace hls _ _
        (M.counitIso.app K).symm hK)
  obtain ⟨Dstd, hDstd, ⟨pstd⟩⟩ :=
    exists_isPerfect_exactPairing_derivedMonoidal Y.toRingedSpace Kstd hKstd
  let pmap := @ExactPairing.map (@DerivedCategory Y.Modules _ _ hstd)
    (@DerivedCategory Y.Modules _ _ hls) _ _
    (@DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal _ _ _ Y.sheaf _ _ hstd)
    (Scheme.Modules.derivedMonoidal Y) M.functor
    (DCAG.SheafOfModules.DerivedMonoidal.modelEquivMonoidal Y.sheaf hstd hls) Kstd Dstd pstd
  let pls := @MonoidalCategory.exactPairingReseat _ _ (Scheme.Modules.derivedMonoidal Y) _ _
    (@DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso _ _ _ Y.sheaf _ _ hls)
    (@DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso _ _ _ Y.sheaf _ _ hls)
    (M.functor.obj Kstd) (M.functor.obj Dstd) pmap
  let pK := @exactPairingCongrLeft _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) _ _ _ pls
    (M.counitIso.app K).symm
  exact ⟨M.functor.obj Dstd,
    (isPerfect_modelEquiv_functor_obj_iff Y.toRingedSpace hstd hls Dstd).2 hDstd, ⟨pK⟩⟩

/-- Let `Y` be a quasi-compact and quasi-separated scheme.  Every compact object of `D_QCoh(𝒪_Y)`
has a right dual for the derived tensor product. -/
theorem nonempty_hasRightDual_of_isCompactObject (Y : Scheme.{u}) [CompactSpace Y]
    [QuasiSeparatedSpace Y] (K : quasiCoherentDerivedCategory Y) (hK : IsCompactObject.{u} K) :
    Nonempty (@HasRightDual _ _ (quasiCoherentDerivedMonoidal Y) K) := by
  obtain ⟨D, hD, ⟨pK⟩⟩ := exists_isPerfect_exactPairing_canonicalDerivedMonoidal Y K.obj
    (isPerfect_of_isCompactObject K hK)
  have hDqc : DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) D :=
    isQuasicoherentDerived_of_isPseudoCoherent Y _
      ((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace _).1 hD).isPseudoCoherent
  let Kd : quasiCoherentDerivedCategory Y := ⟨D, hDqc⟩
  let psub := @ExactPairing.ofFullyFaithful _ _ _ _
    (@ObjectProperty.fullMonoidalSubcategory _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) _
      (quasiCoherent_isMonoidal Y))
    (Scheme.Modules.canonicalDerivedMonoidal Y) (ObjectProperty.ι _)
    (@ObjectProperty.monoidalι _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) _
      (quasiCoherent_isMonoidal Y)) _ _ K Kd pK
  exact ⟨@HasRightDual.mk _ _ (quasiCoherentDerivedMonoidal Y) K Kd
    (@MonoidalCategory.exactPairingReseat _ _
      (@ObjectProperty.fullMonoidalSubcategory _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) _
        (quasiCoherent_isMonoidal Y))
      _ _ (quasiCoherentCurriedTensorIso Y) (Iso.refl _) K Kd psub)⟩

end DCAG.Duality

end
