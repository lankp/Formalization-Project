/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleOfUnit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Categories
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.ExtUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.RepresentedCohomology
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# Vanishing of `Hⁿ(C, 𝒪_C)` for `n ≠ 0, 1` on a curve of genus one

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`).  On a proper genus-one curve `π : T ⟶ Spec K`, seen as
the algebraic space `h_T`, with `𝒪 = structureObj (schemeSpace U)`: `Hom(𝒪, 𝒪[n]) = 0` for
`n ≠ 0, 1` (`hom_structureObj_shift_eq_zero_of_isGenusOneCurve`).  For `n < 0` the source is in
degrees `≤ 0` and the target in degrees `≥ -n > 0` (`structureObj_hom_shift_eq_zero_of_neg`).  For
`n ≥ 2`, `Hom(𝒪, 𝒪[n]) = Hⁿ(h_T, 𝒪)` (`Elliptic.homStructureObjAddEquiv`), which is
`Hⁿ(T, 𝒪_T) = 0` (Stacks 03DW, 03DX through
`isZero_representedCohomology_of_topologicalKrullDim_le`; Stacks 02UZ, `dim T = 1`).

## Main results

* `structureObj_hom_shift_eq_zero_of_neg`: `Hom(𝒪_X, 𝒪_X[n]) = 0` for `n < 0`.
* `hom_structureObj_shift_eq_zero_of_isGenusOneCurve`: `Hom(𝒪_C, 𝒪_C[n]) = 0` for `n ≠ 0, 1`.

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02UZ, 03DW, 03DX.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic


open DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules
attribute [local instance] abelianRepresentedStructureRingSheafAlong
  enoughInjectives_representedModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Hom(𝒪_X, 𝒪_X[n]) = 0` for `n < 0`**, for any algebraic space `X`: `𝒪_X` lies in degrees
`≤ 0` and `𝒪_X[n]` in degrees `≥ -n > 0` (Mathlib's t-structure of the derived category). -/
theorem structureObj_hom_shift_eq_zero_of_neg (X : AlgebraicSpaces B S hS) {n : ℤ} (hn : n < 0)
    (g : structureObj X ⟶ (structureObj X)⟦n⟧) : g = 0 := by
  have e : (structureObj X)⟦n⟧ ≅
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) (-n)).obj
        (SheafOfModules.unit _) :=
    ((DerivedCategory.singleFunctors (Space.Modules.{u, u} B S hS X.1 X.2)).shiftIso n (-n) 0
      (by lia)).app _
  have hGE : DerivedCategory.TStructure.t.IsGE ((structureObj X)⟦n⟧) (-n) :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm (-n)
  have hLE : DerivedCategory.TStructure.t.IsLE (structureObj X) 0 :=
    (inferInstance : ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj
      (SheafOfModules.unit _)).IsLE 0)
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g 0 (-n) (by lia) hLE hGE

/-- **`H^n(C, 𝒪_C) = 0` for `n ≠ 0, 1`** on a proper `K`-curve of genus one `π : C ⟶ Spec K` (the
scheme underlying `U`), seen as an algebraic space: every morphism `𝒪_C ⟶ 𝒪_C[n]` in `D(𝒪_C)` is
zero.  For the fibres in GL26 Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`). -/
theorem hom_structureObj_shift_eq_zero_of_isGenusOneCurve (U : BigFppfOver B S hS)
    {K : Type u} [Field K]
    (π : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of K)) (hπ : IsGenusOneCurve π)
    (hp : IsProper π) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (g : structureObj (schemeSpace U) ⟶ (structureObj (schemeSpace U))⟦n⟧) : g = 0 := by
  rcases lt_or_ge n 0 with hneg | hpos
  · exact structureObj_hom_shift_eq_zero_of_neg _ hneg g
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
  have hm : 1 < m := by lia
  have hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤
      ((1 : ℕ) : WithBot ℕ∞) := le_of_eq (by rw [hπ.topologicalKrullDim_eq_one]; rfl)
  have hZ : IsZero (((globalSectionsAb B S hS (schemeSpace U)).rightDerived m).obj
      (SheafOfModules.unit _)) := by
    rw [isZero_rightDerived_globalSectionsAb_iff]
    exact (isZero_representedCohomology_of_topologicalKrullDim_le U π (SheafOfModules.unit _)
      (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _) hdim hm).of_iso
      (Functor.mapIso _ (representedModuleOfUnitIso B S hS U)).symm
  have hsub := (AddCommGrpCat.isZero_iff_subsingleton.mp hZ)
  exact (homStructureObjAddEquiv (schemeSpace U) (SheafOfModules.unit _) m).injective
    ((Subsingleton.elim _ _).trans (map_zero _).symm)

end DCAG.Examples.Elliptic
