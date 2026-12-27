/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.TwoCategory.Triangulated

/-!
# Triangulated functors as morphisms of `Triang`

A triangulated functor `F : C ⥤ D` is a 1-morphism of the 2-category `Triang` between the objects
given by `C` and `D`; an isomorphism of triangulated functors that commutes with the shifts is an
invertible 2-morphism, and an adjunction that commutes with the shifts is an adjunction in `Triang`.

## Main definitions

* `FourierMukai.CategoricalPreliminaries.Triang.homOf`,
  `FourierMukai.CategoricalPreliminaries.Triang.hom₂Of`,
  `FourierMukai.CategoricalPreliminaries.Triang.isoOf`,
  `FourierMukai.CategoricalPreliminaries.Triang.adjunctionOf`: the 1-morphism, 2-morphism,
  isomorphism and adjunction of `Triang` given by a triangulated functor, a transformation, an
  isomorphism and an adjunction.

## References

* [GL26] Definition B.8 (`def:triang`).
-/

@[expose] public section

universe v u

namespace FourierMukai.CategoricalPreliminaries.Triang

open CategoryTheory Limits Pretriangulated

variable {C D : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

/-- The 1-morphism of `Triang` given by a triangulated functor. -/
def homOf (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    TriangCat.of.{v, u} C ⟶ TriangCat.of.{v, u} D :=
  Hom.mk F

variable {F F' : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] [F'.CommShift ℤ] [F'.IsTriangulated]

/-- The functor underlying the 1-morphism of `Triang` given by a triangulated functor `F` is `F`. -/
@[simp]
theorem homOf_F : (homOf F).F = F :=
  rfl

/-- The 2-morphism of `Triang` given by a natural transformation that commutes with the shifts. -/
def hom₂Of (α : F ⟶ F') [NatTrans.CommShift α ℤ] : homOf F ⟶ homOf F' :=
  { τ := α
    commShift := inferInstanceAs (NatTrans.CommShift α ℤ) }

/-- The natural transformation underlying the 2-morphism of `Triang` given by a transformation `α`
that commutes with the shifts is `α`. -/
@[simp]
theorem hom₂Of_τ (α : F ⟶ F') [NatTrans.CommShift α ℤ] : (hom₂Of α).τ = α :=
  rfl

/-- The isomorphism of `Triang` given by a natural isomorphism that commutes with the shifts. -/
def isoOf (e : F ≅ F') [NatTrans.CommShift e.hom ℤ] : homOf F ≅ homOf F' where
  hom := hom₂Of e.hom
  inv := hom₂Of e.inv
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- The natural transformation underlying the isomorphism of `Triang` given by an isomorphism `e` of
triangulated functors that commutes with the shifts is `e`. -/
@[simp]
theorem isoOf_hom_τ (e : F ≅ F') [NatTrans.CommShift e.hom ℤ] : (isoOf e).hom.τ = e.hom :=
  rfl

/-- The natural transformation underlying the inverse of the isomorphism of `Triang` given by an
isomorphism `e` of triangulated functors that commutes with the shifts is the inverse of `e`. -/
@[simp]
theorem isoOf_inv_τ (e : F ≅ F') [NatTrans.CommShift e.hom ℤ] : (isoOf e).inv.τ = e.inv :=
  rfl

/-- The adjunction of `Triang` given by an adjunction of triangulated functors that commutes with
the shifts. -/
def adjunctionOf {G : D ⥤ C} [G.CommShift ℤ] [G.IsTriangulated] (adj : F ⊣ G) [adj.CommShift ℤ] :
    Bicategory.Adjunction (homOf F) (homOf G) where
  unit :=
    { τ := adj.unit
      commShift := inferInstanceAs (NatTrans.CommShift adj.unit ℤ) }
  counit :=
    { τ := adj.counit
      commShift := inferInstanceAs (NatTrans.CommShift adj.counit ℤ) }
  left_triangle := by
    ext c
    simp [Bicategory.leftZigzag, bicategoricalComp]
  right_triangle := by
    ext c
    simp [Bicategory.rightZigzag, bicategoricalComp]

/-- The unit of the adjunction in `Triang` given by an adjunction of triangulated functors that
commutes with the shifts is the unit of that adjunction. -/
@[simp]
theorem adjunctionOf_unit_τ {G : D ⥤ C} [G.CommShift ℤ] [G.IsTriangulated] (adj : F ⊣ G)
    [adj.CommShift ℤ] : (adjunctionOf adj).unit.τ = adj.unit :=
  rfl

@[simp]
theorem adjunctionOf_counit_τ {G : D ⥤ C} [G.CommShift ℤ] [G.IsTriangulated] (adj : F ⊣ G)
    [adj.CommShift ℤ] : (adjunctionOf adj).counit.τ = adj.counit :=
  rfl

end FourierMukai.CategoricalPreliminaries.Triang
