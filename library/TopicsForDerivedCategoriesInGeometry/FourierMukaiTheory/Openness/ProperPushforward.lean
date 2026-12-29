/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedModulePushforwardLeftTExact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceProper
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide

/-!
# Proper pushforward preserves pseudo-coherence

For a proper morphism `f : Y ⟶ X` of algebraic spaces with `X` Noetherian, `Rf_*` maps
`D^-_coh(Y)` to `D^-_coh(X)` (Stacks 08GK with the way-out argument, cf. 0GG5), hence
pseudo-coherent objects of `D_qc(Y)` to pseudo-coherent objects (Stacks 08IK).  Used for GL26
Remark 2.7 (`rem:rel_perfect_is_free`).

## Main results

* `derivedCategoryBMinus_totalRightDerived_modulePushforward`: `Rf_*` carries `D^-_Coh` into
  `D^-_Coh`, AxiomMath's `AlgebraicGeometry.Space.derivedCategoryBMinus_derivedModulePushforward`
  transported to `DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)`, the body
  of AxiomMath's `derivedModulePushforward B S hS f`.
* `isPseudoCoherent_push_of_isProper`: `Rf_*` preserves pseudo-coherence.

## References

* [Stacks Project, Tags 08GK, 0GG5, 08IK](https://stacks.math.columbia.edu)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace DCAG.Openness

open DCAG.AlgebraicSpace DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

/-- **`Rf_*` carries `D^-_Coh(𝒪_X)` into `D^-_Coh(𝒪_Y)`** for a proper morphism `f : X ⟶ Y` to a
Noetherian algebraic space (Stacks 08GK with the way-out argument, cf. 0GG5): AxiomMath's
`AlgebraicGeometry.Space.derivedCategoryBMinus_derivedModulePushforward`, which states it for
`derivedModulePushforward` (the derived direct image of the morphism of small étale ringed topoi),
transported to `totalRightDerived (modulePushforward f)` along AxiomMath's
`derivedModulePushforwardIsoTotalRightDerived`. -/
theorem derivedCategoryBMinus_totalRightDerived_modulePushforward {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (hY : IsNoetherian B S hS B.contains_terminal Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (hE : derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2) E) :
    derivedCategoryBMinus (isCoherent.{u, u} B S hS Y.1 Y.2)
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) := by
  obtain ⟨⟨a, ha⟩, hc⟩ := derivedCategoryBMinus_derivedModulePushforward B.contains_terminal f hf hY
    E hE
  let e := (derivedModulePushforwardIsoTotalRightDerived B S hS f).app E
  exact ⟨⟨a, fun i hi ↦ (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    fun i ↦ isCoherent_of_iso B S hS Y.2 ((DerivedCategory.homologyFunctor _ i).mapIso e) (hc i)⟩

/-- **Proper pushforward preserves pseudo-coherence** (`D^-_coh`): for `f : Y ⟶ X` proper with
`X` Noetherian and `E ∈ D_qc(Y)` pseudo-coherent, `Rf_*E` is pseudo-coherent.  From
`derivedCategoryBMinus_totalRightDerived_modulePushforward` and Stacks 08IK on `Y` and on `X`. -/
theorem isPseudoCoherent_push_of_isProper
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E)
    (hE : AlgebraicSpace.IsPseudoCoherent Y E) : AlgebraicSpace.IsPseudoCoherent X
      ((push f).obj E) := by
  have hY : IsNoetherianSpace Y := isNoetherianSpace_of_isProperHom f hX hf
  have hc := (Space.isPseudoCoherent_iff_isCoherent_homology B.contains_terminal Y hY ⟨E, hEq⟩).1 hE
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have hR := derivedCategoryBMinus_totalRightDerived_modulePushforward f hf hX E ⟨hc.1, hc.2⟩
  have hRq : Dqc X ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) :=
    fun i ↦ (hR.2 i).toIsQuasicoherentOnSite
  have hRpc : AlgebraicSpace.IsPseudoCoherent X
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E) :=
    (Space.isPseudoCoherent_iff_isCoherent_homology B.contains_terminal X hX ⟨_, hRq⟩).2
      ⟨hR.1, hR.2⟩
  exact isPseudoCoherent_of_iso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E).symm hRpc

end DCAG.Openness
