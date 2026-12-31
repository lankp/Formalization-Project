/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PullbackTensorFunctor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.FirstChernClassDual
public import SchemeTheory.ChowHomologyAndChernClasses.SubbundleTopChern.RankOneInputs
public import SchemeTheory.CohomologyOfSchemes.CurveDegreeDeterminant
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.Divisors.InvertibleMorphismDivisor
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# Invertible modules as complexes with quasi-coherent cohomology

## Main definitions

* `DCAG.Duality.lineSingle`: an invertible module in degree zero.

## Main results

* `DCAG.Duality.nonempty_lineSingle_tensor`, `DCAG.Duality.nonempty_lineSingle_pullback`: tensor
  products and pullbacks.
* `DCAG.Duality.nonempty_dual_lineSingle_tensor`: the dual is an inverse.
-/

@[expose] public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.Duality

open DCAG.RelativeProj

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'

variable {X Y : Scheme.{u}}

/-- The determinant of a finite locally free module of rank two is invertible. -/
theorem isInvertible_exteriorPower_two (M : X.Modules)
    (h : Scheme.Modules.IsFiniteLocallyFreeOfRank M 2) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Scheme.Modules.exteriorPower M 2) :=
  have := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp h
  (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    ((DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X _).mpr
      (Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self M 2))

/-- An invertible module in degree zero, as a complex with quasi-coherent cohomology. -/
def lineSingle (M : X.Modules)
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M) :
    quasiCoherentDerivedCategory X :=
  have := isQuasicoherent_of_isInvertible M
  singleQuasiCoherentDegreeZero M

/-- `lineSingle` is `singleQuasiCoherentDegreeZero`. -/
theorem lineSingle_eq (M : X.Modules)
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M) [M.IsQuasicoherent] :
    lineSingle M h = singleQuasiCoherentDegreeZero M := rfl

/-- Isomorphic invertible modules give isomorphic complexes. -/
def lineSingleIso {M N : X.Modules}
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
    (h' : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N) (e : M ≅ N) :
    lineSingle M h ≅ lineSingle N h' :=
  have := isQuasicoherent_of_isInvertible M
  have := isQuasicoherent_of_isInvertible N
  quasiCoherentSingleIso e

/-- The derived tensor product of invertible modules is their tensor product. -/
theorem nonempty_lineSingle_tensor {M N T : X.Modules}
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
    (h' : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N)
    (h'' : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property T) (e : M ⊗ N ≅ T) :
    Nonempty (lineSingle M h ⊗ lineSingle N h' ≅ lineSingle T h'') := by
  have := isQuasicoherent_of_isInvertible M
  have := isQuasicoherent_of_isInvertible N
  have := isQuasicoherent_of_isInvertible T
  exact nonempty_iso_tensor_quasiCoherentSingle M N T e
    (DCAG.AlgebraicGeometry.DerivedVarieties.Orlov.isFlat_of_isInvertible _
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr h'))

/-- The derived pullback of an invertible module is its pullback. -/
theorem nonempty_lineSingle_pullback (f : X ⟶ Y) {M : Y.Modules}
    (h : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M)
    {T : X.Modules} (h' : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property T)
    (e : (Scheme.Modules.pullback f).obj M ≅ T) :
    Nonempty ((Lp f).obj (lineSingle M h) ≅ lineSingle T h') := by
  have := isQuasicoherent_of_isInvertible M
  have := isQuasicoherent_of_isInvertible T
  have hf := isInvertible_pullback_obj f M h
  have := isQuasicoherent_of_isInvertible ((Scheme.Modules.pullback f).obj M)
  obtain ⟨a⟩ := nonempty_iso_pullback_quasiCoherentSingle f M
    (DCAG.AlgebraicGeometry.DerivedVarieties.Orlov.isFlat_of_isInvertible _
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr h))
  exact ⟨a ≪≫ quasiCoherentSingleIso e⟩

/-- The structure sheaf is invertible. -/
theorem isInvertible_tensorUnit (X : Scheme.{u}) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (𝟙_ X.Modules) :=
  (isInvertible_iff_nonempty_hasInverse _).mpr ⟨hasInverseUnit⟩

/-- Inverse invertible modules give inverse complexes. -/
theorem nonempty_lineSingle_tensor_unit {M N : X.Modules}
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
    (h' : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N)
    (e : M ⊗ N ≅ 𝟙_ _) : Nonempty (lineSingle M h ⊗ lineSingle N h' ≅ 𝟙_ _) := by
  obtain ⟨a⟩ := nonempty_lineSingle_tensor h h' (isInvertible_tensorUnit X) e
  exact ⟨a ≪≫ eqToIso (tensorUnit_quasiCoherentDerivedCategory X).symm⟩

/-- The dual of an invertible module is an inverse. -/
theorem nonempty_dual_tensor (M : X.Modules)
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M) :
    Nonempty (dualSheaf M ⊗ M ≅ 𝟙_ X.Modules) := by
  have : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M :=
    (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr h
  have := DCAG.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 M
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- The dual of an invertible module is an inverse, as a complex. -/
theorem nonempty_dual_lineSingle_tensor (M : X.Modules)
    (h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M) :
    Nonempty (lineSingle (dualSheaf M) (DCAG.Chow.isInvertible_dualSheaf _ (hL := h)) ⊗
      lineSingle M h ≅ 𝟙_ _) :=
  (nonempty_dual_tensor M h).elim fun e ↦ nonempty_lineSingle_tensor_unit _ _ e

end DCAG.Duality
