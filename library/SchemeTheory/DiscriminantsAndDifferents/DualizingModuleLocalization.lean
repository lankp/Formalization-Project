/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingModuleLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Module
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement

/-!
# Moving a relative dualizing module along the target

The relative dualizing module of a finite-open factorization is a tensor product over the
intermediate algebra, so a change of the target carries it along. This file records the three
changes of target that the localization theory of relative dualizing modules needs: transport
along an algebra isomorphism, scalar extension to an away localization, and the identification
of the scalar extension of the target to a localization of the base in which the localizing
element is already invertible.

## Main definitions

* `DCAG.Discriminant.dualizingModuleTensorEquiv` identifies the relative dualizing module with
  the tensor product defining it.
* `DCAG.Discriminant.targetLocalizationMap` is the canonical map into the scalar extension of
  the relative dualizing module along an away localization of the target, which
  `DCAG.Discriminant.targetLocalizationMap_isLocalized` identifies with the localized module.
* `DCAG.Discriminant.dualizingTensorLocalizationEquiv` identifies that scalar extension with
  the relative dualizing module of the localized factorization.

## Implementation notes

The module structures are transported across the symmetry of the tensor product, as in the
construction of the relative dualizing module itself, so the identifications are built from
additive equivalences together with the compatibility of the scalar action.

## References

* [Stacks Project, Tag 0BT2](https://stacks.math.columbia.edu/tag/0BT2)
-/

@[expose] public section

namespace DCAG.Discriminant

universe u v w x y

open Topology
open scoped TensorProduct

/-- The relative dualizing module is by definition a tensor product; this is the identification
of the two, as a linear equivalence over the target. -/
noncomputable def dualizingModuleTensorEquiv
    {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, x} A B) :
    letI : CommRing F.middle := F.commRingMiddle
    letI : Algebra A F.middle := F.algebraMiddle
    letI : Algebra F.middle B := F.algebraTarget
    letI : IsScalarTower A F.middle B := F.scalarTower
    letI : Module F.middle (Module.Dual A F.middle) :=
      algebraDualModule A F.middle
    letI : AddCommGroup (Module.Dual A F.middle ⊗[F.middle] B) := by
      change AddCommGroup (dualizingModule F)
      exact dualizingModule.instAddCommGroup F
    letI : Module B (Module.Dual A F.middle ⊗[F.middle] B) :=
      dualizingModule.instModule F
    dualizingModule F ≃ₗ[B] Module.Dual A F.middle ⊗[F.middle] B := by
  let C := F.middle
  letI : CommRing C := F.commRingMiddle
  letI : Algebra A C := F.algebraMiddle
  letI : Algebra C B := F.algebraTarget
  letI : IsScalarTower A C B := F.scalarTower
  let M := Module.Dual A C
  letI : Module C M := algebraDualModule A C
  letI : Module B (B ⊗[C] M) := TensorProduct.leftModule
  letI : AddCommGroup (M ⊗[C] B) := by
    change AddCommGroup (dualizingModule F)
    exact dualizingModule.instAddCommGroup F
  letI : Module B (M ⊗[C] B) := dualizingModule.instModule F
  let eAdd : dualizingModule F ≃+ (M ⊗[C] B) := {
    toFun := fun m => m
    invFun := fun m => m
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  exact eAdd.toLinearEquiv fun _ _ => rfl

/-- The scalar extension of the relative dualizing module to an away localization of the target
is the relative dualizing module of the localized factorization. -/
noncomputable def dualizingTensorLocalizationEquiv
    {A : Type u} {B : Type v} {Bg : Type w}
    [CommRing A] [CommRing B] [CommRing Bg]
    [Algebra A B] [Algebra B Bg] [Algebra A Bg] [IsScalarTower A B Bg]
    (g : B) [IsLocalization.Away g Bg]
    (F : FiniteOpenFactorization.{u, v, x} A B) :
    Bg ⊗[B] (dualizingModule F) ≃ₗ[Bg] dualizingModule (locFact (Bg := Bg) g F) := by
  let C := F.middle
  letI : CommRing C := F.commRingMiddle
  letI : Algebra A C := F.algebraMiddle
  letI : Algebra C B := F.algebraTarget
  letI : IsScalarTower A C B := F.scalarTower
  letI : Module.Finite A C := F.finite_middle
  letI : Algebra C Bg := (locFact (Bg := Bg) g F).algebraTarget
  letI : IsScalarTower C B Bg := IsScalarTower.of_algebraMap_eq' (by
    ext c
    rfl)
  letI : IsScalarTower A C Bg := (locFact (Bg := Bg) g F).scalarTower
  let FLoc := locFact (Bg := Bg) g F
  letI : CommRing FLoc.middle := FLoc.commRingMiddle
  letI : Algebra A FLoc.middle := FLoc.algebraMiddle
  letI : Module FLoc.middle (Module.Dual A FLoc.middle) :=
    algebraDualModule A FLoc.middle
  let M := Module.Dual A C
  letI : Module C M := algebraDualModule A C
  let es := TensorProduct.comm C M B
  letI : AddCommGroup (M ⊗[C] B) := by
    change AddCommGroup (dualizingModule F)
    exact dualizingModule.instAddCommGroup F
  letI : Module B (M ⊗[C] B) := dualizingModule.instModule F
  letI : Module B (B ⊗[C] M) := TensorProduct.leftModule
  let eSwapRaw : (M ⊗[C] B) ≃ₗ[B] B ⊗[C] M :=
    es.toAddEquiv.toLinearEquiv (by
      intro b z
      change es.toAddEquiv (es.toAddEquiv.symm (b • es.toAddEquiv z)) = _
      exact es.toAddEquiv.apply_symm_apply _)
  let eSwap := (dualizingModuleTensorEquiv F).trans eSwapRaw
  let eBase := eSwap.baseChange B Bg
  let eCancel := TensorProduct.AlgebraTensorModule.cancelBaseChange C B Bg Bg M
  let eTgt := eBase.trans eCancel
  let eComm := TensorProduct.comm C Bg M
  letI : Module Bg (M ⊗[C] Bg) := dualizingModule.instModule (locFact (Bg := Bg) g F)
  let eComm' : Bg ⊗[C] M ≃ₗ[Bg] dualizingModule (locFact (Bg := Bg) g F) :=
    eComm.toAddEquiv.toLinearEquiv (by
      intro b z
      change eComm (b • z) = eComm (b • eComm.symm (eComm z))
      rw [eComm.symm_apply_apply])
  exact eTgt.trans eComm'

/-- The canonical map from the relative dualizing module into its scalar extension along an
away localization of the target. -/
def targetLocalizationMap
    {A : Type u} {B : Type v} {Bg : Type w}
    [CommRing A] [CommRing B] [CommRing Bg]
    [Algebra A B] [Algebra B Bg] [Algebra A Bg] [IsScalarTower A B Bg]
    (g : B) [IsLocalization.Away g Bg]
    (F : FiniteOpenFactorization.{u, v, x} A B) :
    dualizingModule F →ₗ[B] Bg ⊗[B] (dualizingModule F) :=
  TensorProduct.mk B Bg (dualizingModule F) 1

/-- The canonical map into the scalar extension of the relative dualizing module along an away
localization of the target exhibits that scalar extension as the localized module. -/
theorem targetLocalizationMap_isLocalized
    {A : Type u} {B : Type v} {Bg : Type w}
    [CommRing A] [CommRing B] [CommRing Bg]
    [Algebra A B] [Algebra B Bg] [Algebra A Bg] [IsScalarTower A B Bg]
    (g : B) [IsLocalization.Away g Bg]
    (F : FiniteOpenFactorization.{u, v, x} A B) :
    IsLocalizedModule (Submonoid.powers g) (targetLocalizationMap (Bg := Bg) g F) :=
  IsLocalization.tensorProduct_isLocalizedModule
    (R := B) (S := Submonoid.powers g) (A := Bg) (M := dualizingModule F)

end DCAG.Discriminant
