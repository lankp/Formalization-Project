/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ConcentratedDualizingModule
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedUniqueness
import Preliminaries.DerivedCategories.DerivedCategory.Ext.BoundedBelowSplitting

/-!
# Modules that are dualizing complexes up to a shift

Let `R` be a Noetherian ring and `ω` an `R`-module such that the complex with `ω` in a single degree
is a dualizing complex of `R`.

## Main results

* `Dualizing.IsDualizingComplex.bijective_algebraMap_moduleEnd`: every endomorphism of `ω` is the
  multiplication by a unique element of `R`.
* `Dualizing.IsDualizingComplex.finite_of_single`: `ω` is a finite `R`-module.
* `Dualizing.IsDualizingComplex.isMaximalCohenMacaulay_of_single`: if `R` is local, then `ω` is a
  maximal Cohen–Macaulay module.

## References

* [Stacks Project, Tags 0A7B, 0AWS](https://stacks.math.columbia.edu)
-/

public section

open CategoryTheory

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing.IsDualizingComplex

variable {R : Type u} [CommRing R] {ω : Type u} [AddCommGroup ω] [Module R ω] {n : ℤ}

variable (R ω n) in
/-- The cohomology in degree `n` of the complex with `ω` in degree `n` is `ω`. -/
private noncomputable def homologySingleEquiv :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω)) ≃ₗ[R] ω :=
  ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) n).app
    (ModuleCat.of R ω)).toLinearEquiv

variable [IsNoetherianRing R]

/-- If the module `ω`, in degree `n`, is a dualizing complex of `R`, then `R → End_R(ω)` is
bijective.  This is the homothety isomorphism of [Stacks, Tag 0A7B] in degree zero, AxiomMath's
`Dualizing.IsDualizingComplex.bijective_algebraMap_end`, for a module. -/
theorem bijective_algebraMap_moduleEnd (hω : IsDualizingComplex
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω))) :
    Function.Bijective (algebraMap R (Module.End R ω)) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} R) n
  have hF (r : R) : End.of (F.map (ModuleCat.ofHom (algebraMap R (Module.End R ω) r))) =
      (algebraMap R (End (F.obj (ModuleCat.of R ω))) r : End _) := by
    have h : ModuleCat.ofHom (algebraMap R (Module.End R ω) r) = r • 𝟙 (ModuleCat.of R ω) := rfl
    rw [h, F.map_smul]
    exact congrArg (fun x ↦ End.of (r • x)) (F.map_id _)
  refine ⟨fun r s h ↦ hω.bijective_algebraMap_end.1 ?_, fun φ ↦ ?_⟩
  · rw [← hF, ← hF, h]
  · obtain ⟨r, hr⟩ := hω.bijective_algebraMap_end.2 (End.of (F.map (ModuleCat.ofHom φ)))
    exact ⟨r, congrArg ModuleCat.Hom.hom
      (F.map_injective (congrArg End.asHom ((hF r).trans hr)))⟩

/-- If the module `ω`, in degree `n`, is a dualizing complex of `R`, then `ω` is finite. -/
theorem finite_of_single (hω : IsDualizingComplex
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω))) :
    Module.Finite R ω :=
  have := hω.finiteCohomology n
  Module.Finite.equiv (homologySingleEquiv R ω n)

/-- If the module `ω`, in degree `n`, is a dualizing complex of the Noetherian local ring `R`, then
`ω` is maximal Cohen–Macaulay ([Stacks, Tag 0AWS], AxiomMath's
`Dualizing.isMaximalCohenMacaulay_homology_of_concentrated`). -/
theorem isMaximalCohenMacaulay_of_single [IsLocalRing R] (hω : IsDualizingComplex
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω))) :
    Module.IsMaximalCohenMacaulay R ω := by
  have h := isMaximalCohenMacaulay_homology_of_concentrated _ hω n fun i hi ↦
    DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj _ hi.symm
  rw [Module.IsMaximalCohenMacaulay] at h ⊢
  rwa [Module.depth_eq_depth_of_linearEquiv _ (homologySingleEquiv R ω n)] at h

end Dualizing.IsDualizingComplex
