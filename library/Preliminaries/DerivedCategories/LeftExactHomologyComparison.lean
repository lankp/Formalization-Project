/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/LeftExactHomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.RightExactHomologyComparison

/-!
# The comparison `H^n(F X) ⟶ F(H^n X)` of a left exact functor: exactness and composition

For a left exact additive functor `F` between abelian categories,
`DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homologyComparison` is the canonical
comparison `H^n(F X) ⟶ F(H^n X)`.  This file records that it is an isomorphism when `F` is
exact, and how it behaves under composition of functors.

## Main results

* `homologyComparison_comp_of_iso_leftExactHomologyComparison`: for `e : F₁ ⋙ F₂ ≅ F₃`, the
  comparison of `F₃` is the comparison of `F₂` at `F₁(X)` followed by `F₂` of the comparison
  of `F₁`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B]
  [Abelian C]

section Comp

variable (F₁ : A ⥤ B) (F₂ : B ⥤ C) (F₃ : A ⥤ C) [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃]
  (e : F₁ ⋙ F₂ ≅ F₃) (X : CochainComplex A ℤ) (n : ℤ)

/-- For `e : F₁ ⋙ F₂ ≅ F₃`, the cycles comparison of `F₃` at `X`, read through `e`, is the cycles
comparison of `F₂` at `F₁(X)` followed by `F₂` of the cycles comparison of `F₁` at `X`. -/
theorem cyclesComparison_comp_of_iso_leftExactHomologyComparison :
    HomologicalComplex.cyclesMap
        (Functor.mapHomologicalComplexCompIsoOfIsoRightExactHomologyComparison F₁ F₂ F₃ e X).hom
        n ≫
        cyclesComparison F₂ ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) n ≫
        F₂.map (cyclesComparison F₁ X n) =
      cyclesComparison F₃ X n ≫ e.inv.app (X.cycles n) := by
  have := mono_map_iCycles F₁ X n
  apply (cancel_mono (F₂.map (F₁.map (X.iCycles n)))).1
  have h := e.inv.naturality (X.iCycles n)
  dsimp only [Functor.comp_map] at h
  rw [Category.assoc, Category.assoc, ← F₂.map_comp, cyclesComparison_comp_map_iCycles,
    cyclesComparison_comp_map_iCycles, HomologicalComplex.cyclesMap_i, Category.assoc, ← h,
    cyclesComparison_comp_map_iCycles_assoc]
  rfl

/-- **The comparison and composition of left exact functors.**  For `e : F₁ ⋙ F₂ ≅ F₃`, the
comparison of `F₃` at `X`, read through `e`, is the comparison of `F₂` at `F₁(X)` followed by
`F₂` of the comparison of `F₁` at `X`. -/
theorem homologyComparison_comp_of_iso_leftExactHomologyComparison :
    HomologicalComplex.homologyMap
        (Functor.mapHomologicalComplexCompIsoOfIsoRightExactHomologyComparison F₁ F₂ F₃ e X).hom
        n ≫
        homologyComparison F₂ ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) n ≫
        F₂.map (homologyComparison F₁ X n) =
      homologyComparison F₃ X n ≫ e.inv.app (X.homology n) := by
  apply (cancel_epi (((F₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj X).homologyπ n)).1
  have h := e.inv.naturality (X.homologyπ n)
  dsimp only [Functor.comp_map] at h
  rw [HomologicalComplex.homologyπ_naturality_assoc, homologyπ_comp_homologyComparison_assoc,
    ← F₂.map_comp, homologyπ_comp_homologyComparison, F₂.map_comp,
    reassoc_of% (cyclesComparison_comp_of_iso_leftExactHomologyComparison F₁ F₂ F₃ e X n),
    homologyπ_comp_homologyComparison_assoc, h]

include e in
/-- For `e : F₁ ⋙ F₂ ≅ F₃` with the comparison of `F₂` at `F₁(X)` an isomorphism, `F₂` of the
comparison of `F₁` is an isomorphism exactly when the comparison of `F₃` is. -/
theorem isIso_map_homologyComparison_iff_leftExactHomologyComparison
    [IsIso (homologyComparison F₂ ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) n)] :
    IsIso (F₂.map (homologyComparison F₁ X n)) ↔ IsIso (homologyComparison F₃ X n) := by
  rw [← isIso_comp_right_iff _ (e.inv.app (X.homology n)),
    ← homologyComparison_comp_of_iso_leftExactHomologyComparison F₁ F₂ F₃ e X n,
    isIso_comp_left_iff, isIso_comp_left_iff]

end Comp

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison
