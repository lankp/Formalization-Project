/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import TriangulatedCategories.WeakApproximability.Closure
public import TriangulatedCategories.WeakApproximability.CompactThick

/-!
# The zero subcategory

The full triangulated subcategory `ZeroSubcategory C` of the zero objects of a pretriangulated
category `C`, and its weak approximation data: every triangle in it is distinguished, it has
coproducts indexed by any universe and `w`-small morphism types, and it is weakly approximable, both
in the sense of Definition 2.1 of [LP26] and for every coproduct universe `w`.

## Main definitions

* `DCAG.WeakApproximability.zeroObjects`: the zero objects.
* `TriangulatedCategories.WeakApproximability.ZeroSubcategory`: the full subcategory of zero
  objects.
* `DCAG.WeakApproximability.ZeroSubcategory.tStructure`: its trivial `t`-structure.
* `DCAG.WeakApproximability.ZeroSubcategory.weakApproximationData`: weak approximation
  data on it (generator `0`, `A = 1`).

## Main results

* `DCAG.WeakApproximability.ZeroSubcategory.isWeaklyApproximable`: `ZeroSubcategory C` is
  weakly approximable.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe w v u

noncomputable section

section ZeroSubcategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Zero objects. -/
def zeroObjects : ObjectProperty C := fun X ↦ IsZero X

variable {C} in
omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The objects of `zeroObjects C` are the zero objects. -/
theorem zeroObjects_iff {X : C} : zeroObjects C X ↔ IsZero X :=
  .rfl

instance : (zeroObjects C).IsClosedUnderIsomorphisms where
  of_iso e h := IsZero.of_iso h e.symm

instance : (zeroObjects C).ContainsZero := ⟨⟨0, isZero_zero C, isZero_zero C⟩⟩

instance : (zeroObjects C).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ObjectProperty.IsStableUnderShiftBy.mk <| by
    intro X hX
    rw [ObjectProperty.prop_shift_iff]
    exact Functor.map_isZero (shiftFunctor C a) hX

instance : (zeroObjects C).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃

instance : (zeroObjects C).IsTriangulated where

/-- The full triangulated subcategory of zero objects.  An abbreviation, so that the triangulated
structure of a full subcategory applies. -/
abbrev ZeroSubcategory : Type u := (zeroObjects C).FullSubcategory

variable {C}

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Every object of the zero subcategory is a zero object. -/
lemma ZeroSubcategory.isZero (X : ZeroSubcategory C) : IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (zeroObjects C).ι X X.property

/-- Every triangle in `ZeroSubcategory C` is distinguished. -/
lemma ZeroSubcategory.mem_distTriang (T : Triangle (ZeroSubcategory C)) :
    T ∈ distTriang (ZeroSubcategory C) := by
  refine isomorphic_distinguished _ (contractible_distinguished T.obj₁) _ ?_
  exact Triangle.isoMk _ _ (Iso.refl _) ((ZeroSubcategory.isZero _).iso (ZeroSubcategory.isZero _))
    ((ZeroSubcategory.isZero _).iso (ZeroSubcategory.isZero _))
    ((ZeroSubcategory.isZero _).eq_of_src _ _) ((ZeroSubcategory.isZero _).eq_of_src _ _)
    ((ZeroSubcategory.isZero _).eq_of_src _ _)

variable (C)

instance : HasCoproducts.{w} (ZeroSubcategory C) := fun _ ↦
  { has_colimit := fun F ↦ HasColimit.mk
      { cocone :=
          { pt := ⟨0, isZero_zero C⟩
            ι := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ by simp } }
        isColimit :=
          { desc := fun _ ↦ 0
            fac := fun _ _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _
            uniq := fun _ _ _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _ } } }

/-- The trivial `t`-structure on `ZeroSubcategory C`. -/
def ZeroSubcategory.tStructure : TStructure (ZeroSubcategory C) where
  le _ := ⊤
  ge _ := ⊤
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ _ _ _ := (ZeroSubcategory.isZero _).eq_of_src _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one X :=
    ⟨X, X, trivial, trivial, 𝟙 X, 0, 0, ZeroSubcategory.mem_distTriang _⟩

/-- Every object of `ZeroSubcategory C` is in the aisles of its `t`-structure. -/
@[simp]
theorem ZeroSubcategory.tStructure_le (n : ℤ) : (ZeroSubcategory.tStructure C).le n = ⊤ := rfl

/-- **Non-vacuity of Definition 2.1**: `(G, ZeroSubcategory.tStructure C, 1)` satisfies the
conditions of weak approximation data on `ZeroSubcategory C`, for every object `G`. -/
theorem ZeroSubcategory.isWeakApproximationData (G : ZeroSubcategory C) :
    IsWeakApproximationData.{w} G (ZeroSubcategory.tStructure C) 1 where
  A_pos := one_pos
  G_compact := isCompactAb_of_isZero (ZeroSubcategory.isZero _)
  G_isZeroDetecting := isZeroDetecting_iff.mpr fun {E} _ ↦ ZeroSubcategory.isZero E
  G_mem_le := trivial
  hom_vanishing := fun _ _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _
  exists_triangle F _ :=
    ⟨G, F, 0, 𝟙 F, 0, ZeroSubcategory.mem_distTriang _,
      by
        rw [envelope_eq_retractClosure]
        exact ObjectProperty.le_retractClosure _ _
          (Coprod.of_mem _ (shiftInterval_self _ (by lia) (by lia))), trivial⟩

/-- Weak approximation data on `ZeroSubcategory C` (generator `0`, `A = 1`), for every coproduct
universe `w`. -/
def ZeroSubcategory.weakApproximationData :
    WeakApproximationData.{w} (ZeroSubcategory C) where
  G := ⟨0, isZero_zero C⟩
  t := ZeroSubcategory.tStructure C
  A := 1
  isWeakApproximationData := ZeroSubcategory.isWeakApproximationData C _

/-- `ZeroSubcategory C` is weakly approximable for every coproduct universe `w`. -/
theorem ZeroSubcategory.isWeaklyApproximable : IsWeaklyApproximable.{w} (ZeroSubcategory C) :=
  (isWeaklyApproximable_iff _).mpr ⟨ZeroSubcategory.weakApproximationData C⟩

/-- The morphism types of `ZeroSubcategory C` are subsingletons, hence `w`-small for every `w`. -/
instance : LocallySmall.{w} (ZeroSubcategory C) where
  hom_small X Y := by
    have : Subsingleton (X ⟶ Y) := ⟨fun a b ↦ (ZeroSubcategory.isZero X).eq_of_src a b⟩
    infer_instance

end ZeroSubcategory

end

end DCAG.WeakApproximability
