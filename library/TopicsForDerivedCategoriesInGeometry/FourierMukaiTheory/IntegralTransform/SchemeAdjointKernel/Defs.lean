/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CommutativeAlgebra.SheavesOfRings.CotangentComplex
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod

/-!
# Adjoints of integral transforms of schemes

## Main definitions

* `DCAG.IntegralTransform.IsRelativelyPerfectOver`: relative perfectness over a scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- A complex $E$ with quasi-coherent cohomology on a scheme $Y$ is *relatively perfect* over $X$,
for a morphism $f \colon Y \to X$, if $E \otimes^{\mathbf{L}} \mathbf{L}f^*A$ is bounded with
quasi-coherent cohomology for every such complex $A$ on $X$ ([GL26, Definition 4.1]). -/
def IsRelativelyPerfectOver {X Y : Scheme.{u}} (f : Y ⟶ X) (E : DerivedCategory Y.Modules) : Prop :=
  DCAG.Duality.derivedQuasiCoherent Y E ∧ ∀ K : DerivedCategory X.Modules,
    DerivedCategoryB.derivedCategoryBBounded (SheafOfModules.isQuasicoherent X.ringCatSheaf) K →
      DerivedCategoryB.derivedCategoryBBounded (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
          Y.toRingedSpace.sheaf).obj E).obj
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              f.toLRSHom.toShHom).obj K))

end DCAG.IntegralTransform
