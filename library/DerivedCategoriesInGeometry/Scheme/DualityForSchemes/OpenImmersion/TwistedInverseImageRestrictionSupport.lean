/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/TwistedInverseImageRestrictionSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.DerivedCategories.LocalizingAdmissible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement

/-!
# The counit of `j^* ⊣ Rj_*` on the quasi-coherent derived categories

For an open immersion `j : V ⟶ Y`, restriction `j^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_V)` commutes with
shifts, and the counit of `j^* ⊣ Rj_*` is invertible on the quasi-coherent derived categories.

## Main definitions

* `DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrictCommShift`: the commutation of `j^*` with
  shifts.

## Main results

* `DCAG.Duality.OpenImmersion.isIso_liftDerivedRestrictPushforwardAdjunction_counit_app_iff`: the
  counit between full subcategories is invertible at an object if and only if the counit on the
  derived categories is.
* `DCAG.Duality.OpenImmersion.isIso_quasiCoherentDerivedRestrictAdjunction_counit_app`: the counit
  on the quasi-coherent derived categories is invertible.

## References

* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
-/

-- The locally small models of `D(𝒪_X)`, for sheaves on a site and for schemes.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.Duality.OpenImmersion

section Lift

variable {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j]
  (hresj : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)

/-- The functor `j^*` on the quasi-coherent derived categories commutes with shifts. -/
@[instance_reducible]
def quasiCoherentDerivedRestrictCommShift :
    (quasiCoherentDerivedRestrict j hresj).CommShift ℤ :=
  Functor.CommShift.ofComp
    (ObjectProperty.liftCompιIso _
      ((ObjectProperty.ι (DerivedCategoryB.derivedCategoryB
        (A := Y.Modules) (SheafOfModules.isQuasicoherent Y.ringCatSheaf))) ⋙
        derivedRestrict j) hresj) ℤ

attribute [local instance] quasiCoherentDerivedRestrictCommShift

/-- The counit of `j^* ⊣ Rj_*` between full subcategories is invertible at an object if and only if
the counit on the derived categories is. -/
theorem isIso_liftDerivedRestrictPushforwardAdjunction_counit_app_iff
    (A : ObjectProperty (DerivedCategory Y.Modules))
    (B : ObjectProperty (DerivedCategory V.Modules))
    (hres : ∀ K : A.FullSubcategory, B ((derivedRestrict j).obj K.obj))
    (hpush : ∀ L : B.FullSubcategory,
      A ((DCAG.Duality.derivedPushforward j).obj L.obj))
    (E : B.FullSubcategory) :
    IsIso ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app E) ↔
      IsIso ((derivedRestrictPushforwardAdjunction j).counit.app E.obj) := by
  have h : B.ι.map ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app E) =
      (derivedRestrictPushforwardAdjunction j).counit.app E.obj := by
    unfold liftDerivedRestrictPushforwardAdjunction
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    simp [ObjectProperty.liftCompιIso]
  rw [← h]
  exact (isIso_iff_of_reflects_iso _ B.ι).symm

/-- The counit of `j^* ⊣ Rj_*` on the quasi-coherent derived categories is invertible. -/
instance isIso_quasiCoherentDerivedRestrictAdjunction_counit_app
    (E : quasiCoherentDerivedCategory V) :
    IsIso ((quasiCoherentDerivedRestrictAdjunction j hresj hpushj).counit.app E) :=
  (isIso_liftDerivedRestrictPushforwardAdjunction_counit_app_iff j _ _ hresj hpushj E).2
    inferInstance

end Lift

end DCAG.Duality.OpenImmersion

end
