/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Defs

/-!
# Characterizing lemmas for the degrees of a complex at a point

Lemmas on the definitions of
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Points/Defs.lean`: the
largest
cohomological degree at a point as a supremum, and the degrees at a point by the supports of the
cohomology sheaves.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- `supAt K x` is the supremum of the set of degrees `cohomologyDegrees K x`. -/
theorem supAt_eq_sSup (K : D B S hS X) (x : Pts X) : supAt K x = sSup (cohomologyDegrees K x) :=
  rfl

/-- The degree `i` lies in `cohomologyDegrees K x` if and only if `x` lies in the support of
$\mathcal{H}^i(K)$. -/
theorem mem_cohomologyDegrees_iff_mem_supportOfSheaf {K : D B S hS X} {x : Pts X} {i : ℤ} :
    i ∈ cohomologyDegrees K x ↔ x ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj K)) :=
  Iff.rfl

end DCAG.AlgebraicSpace
