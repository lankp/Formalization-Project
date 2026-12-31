/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/ClosedImmersionSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Vanishing of cohomology along a closed immersion

Let `i : E ⟶ X` be a closed immersion and `G` a module on `E`.  Then `Hⁿ(X, i_* G) = 0` if and only
if `Hⁿ(E, G) = 0`.

## Main results

* `isZero_rightDerived_sectionsFunctor_pushforward_iff`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XC
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.Cohomology.ClosedImmersion

/-- For a closed immersion `i : E ⟶ X` one has `Hⁿ(X, i_* G) = 0` if and only if `Hⁿ(E, G) = 0`. -/
theorem isZero_rightDerived_sectionsFunctor_pushforward_iff {E X : Scheme.{u}} (i : E ⟶ X)
    [IsClosedImmersion i] (G : E.Modules) (n : ℕ) :
    IsZero (((DCAG.Cohomology.sectionsFunctor X ⊤).rightDerived n).obj
        ((Scheme.Modules.pushforward i).obj G)) ↔
      IsZero (((DCAG.Cohomology.sectionsFunctor E ⊤).rightDerived n).obj G) := by
  have _ : (ModuleCat.restrictScalars.{u} i.appTop.hom).Additive := ⟨by intros; rfl⟩
  refine (cohomologyObjIsoPushforward i G n).isZero_iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsZero.iff_id_eq_zero]
    refine (ModuleCat.restrictScalars i.appTop.hom).map_injective ?_
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h
  · exact CategoryTheory.Functor.map_isZero _ h

end DCAG.Cohomology.ClosedImmersion
