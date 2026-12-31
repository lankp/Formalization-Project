/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/QcqsPushforwardAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardQuasiCoherence
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# Derived pushforward preserves quasi-coherent cohomology

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y` quasi-compact.
Then `Rf_*` maps `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_Y)`, for any choice of the derived categories. The
statement for complexes, with a K-injective resolution, contains no derived category.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_modulePushforward_of_qcqs`
* `AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_qcqs`
* `DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs`

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

-- The locally small derived categories of modules, of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (derivedPushforward derivedPushforwardUnit isIso_derivedPushforwardUnit_app_of_isKInjective)

universe w u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If `E` is represented by `K`, then `Hⁿ(E)` is quasi-coherent if and only if `Hⁿ(K)` is. -/
private theorem isQuasicoherent_homologyFunctor_iff_of_iso
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    {K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ}
    {E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)} (e : DerivedCategory.Q.obj K ≅ E)
    (n : ℤ) : ((DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n).obj E
      ).IsQuasicoherent ↔ (K.homology n).IsQuasicoherent :=
  have e' := ((DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n).mapIso
    e).symm ≪≫ (DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{u} X.ringCatSheaf) n).app K
  ⟨fun h ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e' h,
    fun h ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e'.symm h⟩

/-! ### The result for complexes -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `K` be a complex of `𝒪_X`-modules with quasi-coherent cohomology and `K ⟶ I` a
quasi-isomorphism into a K-injective complex. Then `f_*I` has quasi-coherent cohomology
([Stacks, Tag 08D5, (1)]). -/
public theorem isQuasicoherent_homology_modulePushforward_of_qcqs
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    {K I : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ}
    (hqc : ∀ n : ℤ, (K.homology n).IsQuasicoherent) (s : K ⟶ I) (hI : I.IsKInjective)
    (hs : QuasiIso s) (i : ℤ) :
    ((((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology i).IsQuasicoherent := by
  set E := DerivedCategory.Qh.obj ((HomotopyCategory.quotient
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (ComplexShape.up ℤ)).obj K) with hE
  have hcoh : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj E).IsQuasicoherent :=
    fun n ↦ (isQuasicoherent_homologyFunctor_iff_of_iso (X := X)
      ((DerivedCategory.quotientCompQhIso _).app K).symm n).2 (hqc n)
  have _ := (DCAG.SmallDerivedCategory.isIso_Qh_map_quotient_map_iff s).2 hs
  have _ := isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom I hI
  let objIso : (derivedPushforward f.toLRSHom.toShHom).obj E ≅
      DerivedCategory.Q.obj (((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
    (derivedPushforward f.toLRSHom.toShHom).mapIso (asIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
      (asIso ((derivedPushforwardUnit f.toLRSHom.toShHom).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
      (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors
        (modulePushforward f.toLRSHom.toShHom)).app I
  exact (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)).prop_of_iso
    ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).mapIso objIso ≪≫
      (DerivedCategory.homologyFunctorFactors
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).app _)
    (isQuasicoherent_homologyFunctor_derivedPushforward f E hcoh i)

end Standard

/-! ### Any choice of the derived categories -/

namespace AnyModel

/-- If `E` has quasi-coherent cohomology, then so has `Rf_*E`, for any choice of the derived
categories ([Stacks, Tag 08D5, (1)]). -/
public theorem isQuasicoherent_homologyFunctor_derivedPushforward_of_qcqs
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.{u} Y.ringCatSheaf)]
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u} Y.ringCatSheaf) i).obj
      ((AnyModel.derivedPushforward.{w} f).obj E)).IsQuasicoherent := by
  set K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have hKcoh : ∀ n : ℤ, (K.homology n).IsQuasicoherent := fun n ↦
    (isQuasicoherent_homologyFunctor_iff_of_iso eQ n).1 (hcoh n)
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_ringCatSheaf X K
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{u} Y.ringCatSheaf) i).app _).symm ≪≫
      (DerivedCategory.homologyFunctor (SheafOfModules.{u} Y.ringCatSheaf) i).mapIso
        ((AnyModel.derivedPushforwardObjIso.{w} f s hI hs).symm ≪≫
          (AnyModel.derivedPushforward.{w} f).mapIso
            ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} X.ringCatSheaf)).app K ≪≫ eQ)))
    (isQuasicoherent_homology_modulePushforward_of_qcqs f hKcoh s hI hs i)

end AnyModel

end AlgebraicGeometry

/-! ### The locally small derived categories -/

namespace DCAG.Duality

/-- If `K` is in `D_QCoh(𝒪_X)`, then `Rf_*K` has quasi-coherent cohomology, for the locally small
derived categories. -/
theorem isQuasicoherent_homology_derivedPushforward_of_qcqs {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    (K : quasiCoherentDerivedCategory X) (i : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent :=
  AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_qcqs
    f K.obj K.2 i

end DCAG.Duality

end
