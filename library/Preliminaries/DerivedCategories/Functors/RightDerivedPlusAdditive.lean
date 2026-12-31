/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso

/-!
# Additivity of the right derived functors

The functors $R^nF$ which the right derived functor of an additive functor $F$ on the bounded below
derived category defines are additive.

## Main results

* `instAdditiveRightDerivedPlus`: $R^nF$ is additive for $F$ additive.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Abelian C] [EnoughInjectives C] [HasDerivedCategory C]
  [Category D] [Abelian D] [HasDerivedCategory D]

/-- The functor $R^nF$ is additive. -/
instance instAdditiveRightDerivedPlus (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (F.rightDerivedPlus n).Additive :=
  inferInstanceAs (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D n).Additive

end CategoryTheory.Functor
