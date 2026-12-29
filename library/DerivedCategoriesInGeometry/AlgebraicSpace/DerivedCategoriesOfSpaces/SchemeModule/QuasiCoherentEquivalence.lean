/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedCoherentScheme
import TriangulatedCategories.EquivalenceOn

/-!
# Quasi-coherent cohomology on a represented algebraic space

The derived category with quasi-coherent cohomology of a scheme and of the algebraic space that it
represents are equivalent.

## Main results

* `IntegralTransform.isEquivalenceOn_dqc_schemeAssociated`: the functor `ε^* : D(T) ⥤ D(h_T)`
  restricts to an equivalence `D_qc(T) ⥤ D_qc(h_T)`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
    AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.Equivalence DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.IntegralTransform

/-- The functor `ε^* : D(T) ⥤ D(h_T)` restricts to an equivalence `D_qc(T) ⥤ D_qc(h_T)`. -/
theorem isEquivalenceOn_dqc_schemeAssociated (T : BigFppfOver B S hS) :
    IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T))
      (Dqc (schemeSpace T)) (schemeAssociated T) :=
  have : (Dqc (schemeSpace T)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc (schemeSpace T)
  let e : (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T)).FullSubcategory ≌
      (Dqc (schemeSpace T)).FullSubcategory := representedQuasicoherentDerivedEquivalence B S hS T
  isEquivalenceOn_of_iso e.functor (representedQuasicoherentEquivalenceFunctorCompιIso T)

end DCAG.IntegralTransform
