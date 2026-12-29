/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualizingUniqueness/ChartShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DualizingUniqueness.ChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineKernelBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexLocalShift

/-!
# Two objects of `D(𝒪_X)` which are shifts of each other on étale charts
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

variable {B S hS X}

/-- For an equivalence `e : C ≌ D`, a morphism `g : c' ⟶ e.functor.obj U` factors as
`e.counitInv.app c'` followed by the image under `e.functor` of
`e.inverse.map g ≫ e.unitInv.app U`. -/
theorem eq_counitInv_comp_map {C D : Type*} [Category C] [Category D] (e : C ≌ D) {c' : D} {U : C}
    (g : c' ⟶ e.functor.obj U) :
    g = e.counitInv.app c' ≫ e.functor.map (e.inverse.map g ≫ e.unitInv.app U) := by
  rw [Functor.map_comp, Equivalence.fun_inv_map, ← Equivalence.counit_app_functor]
  simp

end AlgebraicGeometry.Space
