/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/CoextendRestrictComparison/A72.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
import Preliminaries.CommutativeAlgebra.Ext.DerivedHomFiniteness

/-!
# Derived coextension of scalars preserves finite cohomology

Let `f : A → B` be a finite homomorphism of Noetherian rings. The derived coextension of scalars
`RHom_A(B, -)` sends bounded below complexes with finite cohomology to such complexes.

## Main results

* `Dualizing.isBoundedBelowCoherent_obj_rightDerivedCoextendScalars`: the statement above.

## Implementation notes

The derived functor is given by its universal property. Over a Noetherian ring the coherent modules
are the finite ones.

## References

* [Stacks Project, Tag 0A72](https://stacks.math.columbia.edu/tag/0A72)
-/

@[expose] public section

universe u v w

namespace Dualizing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open DCAG.DerivedHomFiniteness

attribute [local instance] HasDerivedCategory.standard

/-- Let `f : A → B` be a finite homomorphism. Then `B` in a larger universe is a finite `A`-module.
-/
private theorem finite_ulift_of_finite {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Finite) :
    Module.Finite A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B (ULift.{v} B))) := by
  let : Algebra A B := f.toAlgebra
  have : Module.Finite A B := hf
  exact Module.Finite.ulift

/-- Let `f : A → B` be a finite homomorphism of Noetherian rings and `K` a bounded below complex of
`A`-modules with finite cohomology. Then `RHom_A(B, K)` is bounded below with finite cohomology. -/
@[stacks 0A72]
theorem isBoundedBelowCoherent_obj_rightDerivedCoextendScalars
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [HasDerivedCategory (ModuleCat.{max v u} A)] [HasDerivedCategory (ModuleCat.{max v u} B)]
    (f : A →+* B) (hf : f.Finite)
    (RF : DerivedCategory (ModuleCat.{max v u} A) ⥤ DerivedCategory (ModuleCat.{max v u} B))
    (alpha : (ModuleCat.coextendScalars f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor alpha
      (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (ComplexShape.up ℤ))]
    {K : DerivedCategory (ModuleCat.{max v u} A)}
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} A ↦ Module.Finite A M) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} B ↦ Module.Finite B M) (RF.obj K) := by
  let : Small.{max v u} A := small_max A
  obtain ⟨⟨a, ha⟩, hcoh⟩ := hK
  have : K.IsGE a := (DerivedCategory.isGE_iff K a).2 ha
  let M : ModuleCat.{max v u} A :=
    (ModuleCat.restrictScalars f).obj (ModuleCat.of B (ULift.{v} B))
  have : Module.Finite A M := finite_ulift_of_finite f hf
  have hComparison :=
    Dualizing.derivedCoextendScalarsHomologyLinearEquivExt.{u, v} f RF alpha
  refine ⟨⟨a, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
  · let e := hComparison.linearEquiv K i
    have : (K⟦i⟧).IsGE (a - i) :=
      DerivedCategory.TStructure.t.isGE_shift K a i (a - i) (by lia)
    have hzero : Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M) K i) :=
      ⟨fun x y ↦ (DerivedCategory.TStructure.t.zero x 0 (a - i) (by lia)).trans
        (DerivedCategory.TStructure.t.zero y 0 (a - i) (by lia)).symm⟩
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun x y ↦ e.injective (hzero.elim (e x) (e y))⟩
  · let H := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) i).obj (RF.obj K)
    have : Module.Finite A (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M) K i) :=
      finite_ext_of_isGE M K a hcoh i
    have : Module.Finite A ((ModuleCat.restrictScalars f).obj H) :=
      Module.Finite.equiv (hComparison.linearEquiv K i).symm
    exact finite_of_restrictScalars_finite f H

end Dualizing
