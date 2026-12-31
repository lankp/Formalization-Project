/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/LeftExactHomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.RightExactHomologyComparison

/-!
# The map `H^n(F X) ⟶ F(H^n X)` of a left exact functor and composition

## Main results

* `homologyComparison_comp_of_iso_leftExactHomologyComparison`: for `F₁ ⋙ F₂ ≅ F₃`, the map of `F₃`
  is the map of `F₂` at `F₁(X)` followed by the image under `F₂` of the map of `F₁`.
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

/-- For `e : F₁ ⋙ F₂ ≅ F₃`, the map `Z^n(F₃ X) ⟶ F₃(Z^n X)` is, up to `e`, the one of `F₂` at
`F₁(X)` followed by the image under `F₂` of the one of `F₁`. -/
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
    cyclesComparison_comp_map_iCycles_assoc,
    Functor.mapHomologicalComplexCompIsoOfIsoRightExactHomologyComparison_hom_f]

/-- For `e : F₁ ⋙ F₂ ≅ F₃`, the map `H^n(F₃ X) ⟶ F₃(H^n X)` is, up to `e`, the one of `F₂` at
`F₁(X)` followed by the image under `F₂` of the one of `F₁`. -/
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
/-- Let `e : F₁ ⋙ F₂ ≅ F₃`. If `H^n(F₂ F₁ X) ⟶ F₂(H^n(F₁ X))` is an isomorphism, then the image
under `F₂` of `H^n(F₁ X) ⟶ F₁(H^n X)` is one if and only if `H^n(F₃ X) ⟶ F₃(H^n X)` is. -/
theorem isIso_map_homologyComparison_iff_leftExactHomologyComparison
    [IsIso (homologyComparison F₂ ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) n)] :
    IsIso (F₂.map (homologyComparison F₁ X n)) ↔ IsIso (homologyComparison F₃ X n) := by
  rw [← isIso_comp_right_iff _ (e.inv.app (X.homology n)),
    ← homologyComparison_comp_of_iso_leftExactHomologyComparison F₁ F₂ F₃ e X n,
    isIso_comp_left_iff, isIso_comp_left_iff]

end Comp

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison
