/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/Abstract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.Duality.KoszulGeneration.TruncationCriterion
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Generators

/-!
# Objects killed by the left adjoint of an adjunction

Let `L ⊣ R` be an adjunction of categories with shift, where `L` commutes with the shift, and let
`L(K) = 0`. Then every morphism `K⟦a⟧ ⟶ R(Y)` is zero. These are the formal steps of
[Stacks, Tag 09IR].

## Main results

* `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj`: the
  objects `R(Y)` are right orthogonal to the shifts of `K`.
* `CategoryTheory.ObjectProperty.isIso_map_unit_of_isIso_counit`: `L(E) ⟶ L(R(L(E)))` is an
  isomorphism if the counit at `L(E)` is one.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

section Shift

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ]

omit [Preadditive C] in
/-- If `L` commutes with the shift and `L(K) = 0`, then `L(K⟦a⟧) = 0`. -/
theorem isZero_map_shift_of_isZero_map {K : C} (hK : IsZero (L.obj K)) (a : ℤ) :
    IsZero (L.obj (K⟦a⟧)) :=
  ((shiftFunctor D a).map_isZero hK).of_iso ((L.commShiftIso (A := ℤ) a).app K)

include adj in
/-- If `L ⊣ R` and `L(K) = 0`, then `R(Y)` is right orthogonal to the shifts of `K`. -/
theorem rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj {K : C}
    (hK : IsZero (L.obj K)) (Y : D) :
    ((singleton K).shiftClosure ℤ).rightOrthogonal (R.obj Y) := by
  rw [rightOrthogonal_shiftClosure_ofObj_iff]
  intro _ a f
  exact (DCAG.DerivedTruncation.subsingleton_hom_rightAdjoint_obj_of_isZero adj
    (isZero_map_shift_of_isZero_map hK a) Y).allEq f 0

end Shift

section Counit

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- If the counit of `L ⊣ R` at `L(E)` is an isomorphism, then so is `L(E) ⟶ L(R(L(E)))`. -/
theorem isIso_map_unit_of_isIso_counit (E : C) (hE : IsIso (adj.counit.app (L.obj E))) :
    IsIso (L.map (adj.unit.app E)) := by
  have h : L.map (adj.unit.app E) ≫ adj.counit.app (L.obj E) = 𝟙 _ :=
    adj.left_triangle_components E
  rw [← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

end Counit

end CategoryTheory.ObjectProperty

end
