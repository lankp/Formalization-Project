/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/AffineBaseCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.ConnectedComponents
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.LimitsOfSchemes.VanishingLocal

/-!
# Vanishing of cohomology and of higher direct images over an affine base
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- Let `g : X₀ ⟶ Y₀` be quasi-compact and quasi-separated with `Y₀` affine. If the `i`-th
cohomology of a quasi-coherent module on `X₀` vanishes, then so does its `i`-th higher direct
image. -/
theorem isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
    {X₀ Y₀ : Scheme.{u}} (g : X₀ ⟶ Y₀) [QuasiCompact g] [QuasiSeparated g] [IsAffine Y₀]
    (i : ℤ) (F : X₀.Modules) [F.IsQuasicoherent]
    (hcoh : IsZero (((moduleGlobalSections X₀).rightDerivedPlus i).obj F)) :
    IsZero (((Scheme.Modules.pushforward g).rightDerivedPlus i).obj F) := by
  let R := ModuleCat.restrictScalars.{u} g.appTop.hom
  have _ : R.Additive := ⟨by intros; rfl⟩
  exact isZero_of_isZero_sections_of_isAffine _ ((R.map_isZero hcoh).of_iso
    ((cohomologyIsoGlobalSectionsRightDerivedPushforward g i).app ⟨F, inferInstance⟩).symm)

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
