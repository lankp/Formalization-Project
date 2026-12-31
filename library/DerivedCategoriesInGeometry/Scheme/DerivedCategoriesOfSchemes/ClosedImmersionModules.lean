/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineConservative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentModules
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularRightAdjoint.Vanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AnyModelRightAdjoint.QcqsRightAdjointAnyModel
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion

/-!
# Derived direct images of modules along closed immersions

The derived direct image along a closed immersion $i$ is exact and detects zero objects, and on
modules it is fully faithful.

## Main results

* `DCAG.Duality.isZero_of_isZero_pushforward_of_isAffineHom`: $\mathbf{R}f_*K = 0$ only for $K = 0$,
  for an affine morphism $f$.
* `DCAG.Duality.nonempty_iso_single_shift_of_pushforward_iso`: a complex with the derived direct
  image of a shifted module is that shifted module.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.Duality

open DerivedPushforward

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward

/-- **The derived direct image along an affine morphism is exact**: $H^n(\mathbf{R}f_*K) \cong
f_*H^n(K)$ for a complex with quasi-coherent cohomology. -/
def homologyPushforwardIso {X Y : Scheme.{u}} [CompactSpace Y] (f : X ⟶ Y) [IsAffineHom f]
    [QuasiCompact f] [QuasiSeparated f] (K : quasiCoherentDerivedCategory X) (n : ℤ) :
    (DerivedCategory.homologyFunctor Y.Modules n).obj ((Rp f).obj K).obj ≅
      (Scheme.Modules.pushforward f).obj
        ((DerivedCategory.homologyFunctor X.Modules n).obj K.obj) :=
  let e (Z : Scheme.{u}) (m : ℤ) := DCAG.DerivedModel.modelHomologyFunctorIso
    (Scheme.Modules.hasDerivedCategory Z) (HasDerivedCategory.standard Z.Modules) m
  let E := (DCAG.Perfect.derivedEquivalence (Scheme.Modules.hasDerivedCategory X)
    (HasDerivedCategory.standard X.Modules)).functor.obj K.obj
  ((e Y n).app _).symm ≪≫ (@DerivedCategory.homologyFunctor _ _ _
      (HasDerivedCategory.standard Y.Modules) n).mapIso
        ((AnyModel.derivedPushforwardModelIso f (Scheme.Modules.hasDerivedCategory X)
          (Scheme.Modules.hasDerivedCategory Y) (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _)).app K.obj) ≪≫
    @DCAG.AlgebraicGeometry.AffinePushforwardTExactness.homologyDerivedPushforwardIso _ _ f _ E
      (fun m ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso ((e X m).app K.obj).symm
        (K.property m)) n ≪≫ (Scheme.Modules.pushforward f).mapIso ((e X n).app K.obj)

/-- The derived direct image along an affine morphism detects zero objects. -/
theorem isZero_of_isZero_pushforward_of_isAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y]
    [IsAffineHom f] [QuasiCompact f] [QuasiSeparated f]
    {K : quasiCoherentDerivedCategory X} (h : IsZero ((Rp f).obj K)) : IsZero K :=
  ObjectProperty.isZero_fullSubcategory_of_isZero_obj <| isZero_of_forall_isZero_homology _ fun n ↦
    isZero_homology_of_isZero_homology_derivedPushforward_of_isAffineHom f K.obj K.property n
      ((DerivedCategory.homologyFunctor Y.Modules n).map_isZero ((ObjectProperty.ι _).map_isZero h))

section ClosedImmersion

variable {V X : Scheme.{u}} [CompactSpace X] (i : V ⟶ X) [IsClosedImmersion i]

/-- A complex with the derived direct image of a module is that module. -/
theorem nonempty_iso_single_of_pushforward_iso {K : quasiCoherentDerivedCategory V} {M : V.Modules}
    [M.IsQuasicoherent] (e : (Rp i).obj K ≅ (Rp i).obj (singleQuasiCoherentDegreeZero M)) :
    Nonempty (K ≅ singleQuasiCoherentDegreeZero M) := by
  let T := singleQuasiCoherentDegreeZero M
  let e' (n : ℤ) := (DerivedCategory.homologyFunctor X.Modules n).mapIso
    ((ObjectProperty.ι _).mapIso e)
  have hT (n : ℤ) (hn : n ≠ 0) :
      IsZero ((DerivedCategory.homologyFunctor V.Modules n).obj T.obj) := by
    rcases lt_or_gt_of_ne hn with hn | hn
    · exact DerivedCategory.isZero_of_isGE
        ((DerivedCategory.singleFunctor V.Modules 0).obj M) 0 n hn
    · exact DerivedCategory.isZero_of_isLE
        ((DerivedCategory.singleFunctor V.Modules 0).obj M) 0 n hn
  obtain ⟨k⟩ := KoszulRegular.nonempty_iso_singleFunctor_homology K.obj 0 fun n hn ↦
    isZero_homology_of_isZero_homology_derivedPushforward_of_isAffineHom i K.obj K.property n
      ((((Scheme.Modules.pushforward i).map_isZero (hT n hn)).of_iso
        (homologyPushforwardIso i T n)).of_iso (e' n))
  let m : (Scheme.Modules.pushforward i).obj
        ((DerivedCategory.homologyFunctor V.Modules 0).obj K.obj) ≅
      (Scheme.Modules.pushforward i).obj M :=
    (homologyPushforwardIso i K 0).symm ≪≫ e' 0 ≪≫
      homologyPushforwardIso i T 0 ≪≫ (Scheme.Modules.pushforward i).mapIso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso V.Modules 0).app M)
  exact ⟨ObjectProperty.isoMk _ (k ≪≫ (DerivedCategory.singleFunctor V.Modules 0).mapIso
    ((Scheme.Modules.pushforward i).preimageIso m))⟩

/-- A complex with the derived direct image of a shifted module is that shifted module. -/
theorem nonempty_iso_single_shift_of_pushforward_iso {K : quasiCoherentDerivedCategory V}
    {M : V.Modules} [M.IsQuasicoherent] {n : ℤ}
    (e : (Rp i).obj K ≅ (Rp i).obj ((singleQuasiCoherentDegreeZero M)⟦n⟧)) :
    Nonempty (K ≅ (singleQuasiCoherentDegreeZero M)⟦n⟧) := by
  obtain ⟨k⟩ := nonempty_iso_single_of_pushforward_iso i (K := K⟦-n⟧) (M := M)
    (((Rp i).commShiftIso (-n)).app K ≪≫ (shiftFunctor _ (-n)).mapIso e ≪≫
      (((Rp i).commShiftIso (-n)).app _).symm ≪≫
        (Rp i).mapIso ((shiftEquiv _ n).unitIso.app _).symm)
  exact ⟨((shiftEquiv _ n).counitIso.app K).symm ≪≫ (shiftFunctor _ n).mapIso k⟩

end ClosedImmersion

end DCAG.Duality
