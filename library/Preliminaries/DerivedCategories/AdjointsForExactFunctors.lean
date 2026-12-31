/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/AdjointsForExactFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.Tags.StacksAttribute

/-!
# Adjoints of exact functors

## Main results

* `isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero`: a fully faithful exact functor of
  pretriangulated categories with an exact right adjoint whose kernel is zero is an equivalence.

## References

* [Stacks Project, Tag 09J1](https://stacks.math.columbia.edu/tag/09J1)
* [Stacks Project, Tag 0A8D](https://stacks.math.columbia.edu/tag/0A8D)
-/

@[expose] public section

add_to_stacks 0A8D "the commutation of the right adjoint with the shift"
  CategoryTheory.Adjunction.rightAdjointCommShift
add_to_stacks 0A8D "additivity of the right adjoint"
  CategoryTheory.Adjunction.right_adjoint_additive
add_to_sga "4 XVII 2.2.13.1" "special case" CategoryTheory.Adjunction.right_adjoint_additive
add_to_stacks 0A8D "the right adjoint preserves distinguished triangles"
  CategoryTheory.Adjunction.isTriangulated_rightAdjoint
add_to_sga "4½ Etat_0 2.6.7" "more general" CategoryTheory.Adjunction.isTriangulated_rightAdjoint

open CategoryTheory CategoryTheory.Triangulated CategoryTheory.Limits

universe v v' u u'

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v'} D']
  [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  [IsTriangulated D] [IsTriangulated D']

variable (F : D ⥤ D') (G : D' ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ]

omit [IsTriangulated D] [IsTriangulated D'] in
/-- Let `F : D ⥤ D'` be a fully faithful exact functor of pretriangulated categories with an exact
right adjoint `G`. If every object `X` with `G(X) = 0` is zero, then `F` is an equivalence. -/
@[stacks 09J1]
theorem isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero
    [F.IsTriangulated] [G.IsTriangulated] [F.Full] [F.Faithful]
    (adj : F ⊣ G)
    (hker : ∀ X : D', IsZero (G.obj X) → IsZero X) :
    F.IsEquivalence := by
  have hunit : IsIso adj.unit := Adjunction.unit_isIso_of_L_fully_faithful adj
  have hess : F.EssSurj := ⟨fun X ↦ by
    obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle (adj.counit.app X)
    have hGiso : IsIso (G.map (adj.counit.app X)) :=
      IsIso.of_isIso_comp_left (adj.unit.app (G.obj X)) (G.map (adj.counit.app X))
    have : IsIso (adj.counit.app X) :=
      (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).mp <| hker Z <|
        Pretriangulated.Triangle.isZero₃_of_isIso₁
          (G.mapTriangle.obj (Pretriangulated.Triangle.mk (adj.counit.app X) g h))
          (G.map_distinguished _ hT) hGiso
    exact ⟨G.obj X, ⟨asIso (adj.counit.app X)⟩⟩⟩
  exact { faithful := inferInstance, full := inferInstance, essSurj := hess }

end
