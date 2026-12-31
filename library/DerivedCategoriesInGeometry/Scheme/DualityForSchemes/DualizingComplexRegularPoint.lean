/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingBridge
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexStalk
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RegularLocal
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
import Preliminaries.DerivedCategories.SingleHomology
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# The cohomology sheaves of a dualizing complex at a regular point

At a point `x` with a regular local ring exactly one cohomology sheaf of a dualizing complex has a
nonzero stalk, and this stalk is free of rank one.

## Main results

* `DCAG.Duality.IsDualizingComplex.exists_stalk_homology_iso`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (1) and
  Definition 9.9 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0AWX.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe w u

namespace DCAG.Duality

/-- At a point `x` with a regular local ring the stalks of the cohomology sheaves of a dualizing
complex are zero in all degrees but one, and in this degree the stalk is isomorphic to the local
ring. -/
theorem IsDualizingComplex.exists_stalk_homology_iso {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∃ m : ℤ, Nonempty ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj
        ((DerivedCategory.homologyFunctor X.Modules m).obj K) ≅
          ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) ∧
      ∀ i ≠ m, IsZero ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj K)) := by
  let F := DCAG.ModuleSkyscraper.modulesStalkFunctor X x
  let E : modulesStalkFunctor x ≅ F := restrictScalarsStalkFunctorIso x
  obtain ⟨m, ⟨e⟩⟩ := (hK.stalk x).exists_iso_single_of_isRegularLocalRing
  have f (i : ℤ) := (E.app ((DerivedCategory.homologyFunctor X.Modules i).obj K)).symm ≪≫
    (((modulesStalkFunctor x).mapDerivedCategoryHomologyIso i).app K).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso e
  exact ⟨m, ⟨f m ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ m).app _⟩,
    fun i hi ↦ (DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ hi.symm).of_iso (f i)⟩

end DCAG.Duality
