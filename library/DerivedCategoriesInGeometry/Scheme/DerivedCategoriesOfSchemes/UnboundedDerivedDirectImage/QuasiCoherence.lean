/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/UnboundedDerivedDirectImage/QuasiCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# The derived direct image on modules on schemes

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. The derived direct image
`Rf_* : D(𝒪_X) ⥤ D(𝒪_S)` is a triangulated functor.

## Main definitions

* `AlgebraicGeometry.derivedPushforwardModules`: the derived direct image on the derived categories
  of `Scheme.Modules`.
* `AlgebraicGeometry.derivedPushforwardModulesUnit`: the comparison from the direct image.

## Main results

* `AlgebraicGeometry.derivedPushforwardModules_isTriangulated`: `Rf_*` is triangulated.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry

universe u

-- The imports are stated for the standard model; it takes precedence over the locally small one.
attribute [local instance 2000] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The unbounded derived direct image `Rf_* : D(𝒪_X) ⥤ D(𝒪_S)` on the derived categories of
`Scheme.Modules`. It is reducible, so that lemmas on `RingedSpace.derivedPushforward` apply to it.
-/
abbrev derivedPushforwardModules : DerivedCategory X.Modules ⥤ DerivedCategory S.Modules :=
  RingedSpace.derivedPushforward f.toLRSHom.toShHom

/-- The canonical map from the direct image to `derivedPushforwardModules`. -/
abbrev derivedPushforwardModulesUnit :
    (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedPushforwardModules f :=
  RingedSpace.derivedPushforwardUnit f.toLRSHom.toShHom

/-- The functor `derivedPushforwardModules` is a right derived functor of the direct image. -/
instance derivedPushforwardModules_isRightDerivedFunctor :
    (derivedPushforwardModules f).IsRightDerivedFunctor (derivedPushforwardModulesUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  RingedSpace.derivedPushforward_isRightDerivedFunctor f.toLRSHom.toShHom

/-- The unbounded derived direct image commutes with the shift. -/
instance instCommShiftDerivedPushforwardModules : (derivedPushforwardModules f).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (derivedPushforwardModulesUnit f)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ

/-- The unbounded derived direct image is a triangulated functor. -/
instance derivedPushforwardModules_isTriangulated :
    (derivedPushforwardModules f).IsTriangulated :=
  DCAG.Injectives.rightDerivedFunctor_isTriangulated
    (Scheme.Modules.pushforward f) (derivedPushforwardModules f)
    (derivedPushforwardModulesUnit f)

/-! ### A module in a single degree -/

/-- **The derived direct image of a quasi-coherent module in degree zero has quasi-coherent
cohomology.** On a bounded below object the unbounded derived direct image agrees with the bounded
below one, and the cohomology of that is the higher direct image, which is quasi-coherent by
`DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage`. -/
theorem isQuasicoherent_homology_derivedPushforward_single_zero (M : X.Modules)
    (hM : M.IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((derivedPushforwardModules f).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M))).IsQuasicoherent := by
  have : M.IsQuasicoherent := hM
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    (Scheme.Modules.pushforward f) (derivedPushforwardModules f)
    (derivedPushforwardModulesUnit f)
    (fun I hI ↦ @isIso_app_isKInjective_of_isRightDerivedFunctor X _ _ _ _ _
      (Scheme.Modules.pushforward f)
      (inferInstanceAs (Scheme.Modules.pushforward f).Additive)
      (derivedPushforwardModules f) (derivedPushforwardModulesUnit f)
      (derivedPushforwardModules_isRightDerivedFunctor f) I hI)
    ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M) 0 (by
      change ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsGE 0
      infer_instance)
  exact isQuasicoherent_of_iso S _ _ ((DerivedCategory.homologyFunctor S.Modules i).mapIso e).symm
    (DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage f M i)

/-- Being in `D_QCoh(𝒪_S)` is invariant under isomorphism. -/
private theorem derivedCategoryB_of_iso (S : Scheme.{u}) {A B : DerivedCategory S.Modules}
    (e : A ≅ B)
    (h : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf) A) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf) B :=
  fun i ↦ (DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms
    (SheafOfModules.isQuasicoherent S.ringCatSheaf)
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre S)).of_iso
    e h i

/-- **The derived direct image of a quasi-coherent module in a single degree has quasi-coherent
cohomology.** `M[-c]` is a shift of `M[0]`, the derived direct image commutes with the shift, and
`D_QCoh(𝒪_S)` is stable under the shift. -/
theorem isQuasicoherent_homology_derivedPushforward_singleFunctor (M : X.Modules)
    (hM : M.IsQuasicoherent) (c i : ℤ) :
    ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((derivedPushforwardModules f).obj
        ((DerivedCategory.singleFunctor X.Modules c).obj M))).IsQuasicoherent := by
  have hzero : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent S.ringCatSheaf)
      ((derivedPushforwardModules f).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M)) :=
    fun j ↦ isQuasicoherent_homology_derivedPushforward_single_zero f M hM j
  have hshift := DerivedCategoryB.derivedCategoryB_shift_mem
    (SheafOfModules.isQuasicoherent S.ringCatSheaf)
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre S) (-c) hzero
  exact derivedCategoryB_of_iso S
    ((((derivedPushforwardModules f).commShiftIso (-c)).app
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)).symm ≪≫
    (derivedPushforwardModules f).mapIso
      (((DerivedCategory.singleFunctors X.Modules).shiftIso (-c) c 0 (by lia)).app M)) hshift i

end AlgebraicGeometry

end
