/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingModuleLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement

/-!
# The relative dualizing module of a localization of the target

Let `A → B' → B` be a finite-open factorization and `g ∈ B`. The factorization induced on `B_g` has
the relative dualizing module `B_g ⊗_B ω_{B/A}`.

## Main definitions

* `DCAG.Discriminant.dualizingModuleCommEquiv`: the relative dualizing module with the factors
  of the tensor product exchanged.
* `DCAG.Discriminant.dualizingTensorLocalizationEquiv`: the scalar extension of the relative
  dualizing module to an away localization of the target is the relative dualizing module of the
  localized factorization.
* `DCAG.Discriminant.targetLocalizationMap`: the canonical map from the relative dualizing module
  into its scalar extension along an away localization of the target.

## Main results

* `DCAG.Discriminant.targetLocalizationMap_isLocalized`: the canonical map into the scalar extension
  of the relative dualizing module along an away localization of the target exhibits that scalar
  extension as the localized module.

## References

* [Stacks Project, Tag 0BT2](https://stacks.math.columbia.edu/tag/0BT2)
-/

@[expose] public section

namespace DCAG.Discriminant

universe u v w x y

open Topology
open scoped TensorProduct

/-- The relative dualizing module with the factors of the tensor product exchanged. -/
noncomputable def dualizingModuleCommEquiv
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, x} A B) :
    letI : Module F.middle (Module.Dual A F.middle) := algebraDualModule A F.middle
    dualizingModule F ≃ₗ[B] B ⊗[F.middle] Module.Dual A F.middle :=
  letI : Module F.middle (Module.Dual A F.middle) := algebraDualModule A F.middle
  let e : dualizingModule F ≃+ B ⊗[F.middle] Module.Dual A F.middle :=
    (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv
  e.toLinearEquiv fun _ _ ↦ AddEquiv.apply_symm_apply _ _

/-- The scalar extension of the relative dualizing module to an away localization of the target is
the relative dualizing module of the localized factorization. -/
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
  letI : Module C (Module.Dual A C) := algebraDualModule A C
  exact (((dualizingModuleCommEquiv F).baseChange B Bg).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C B Bg Bg (Module.Dual A C))).trans
    (dualizingModuleCommEquiv (locFact (Bg := Bg) g F)).symm

/-- The canonical map from the relative dualizing module into its scalar extension along an away
localization of the target. -/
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
