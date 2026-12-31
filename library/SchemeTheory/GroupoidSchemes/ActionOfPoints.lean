/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import SchemeTheory.Varieties.Geometrically.ReducedProduct

/-!
# Actions given on points

Over an algebraically closed field, morphisms from a reduced scheme locally of finite type to a
separated one are determined by their values at the rational points.  Hence a morphism from
`G ⊗ Y` to `Y` that satisfies the axioms of an action at the rational points is an action.

## Main definitions

* `AlgebraicGeometry.modObjOfPoints`: the action given by such a morphism.

## Main results

* `AlgebraicGeometry.Over.hom_ext_of_points`: equality of morphisms can be tested at the rational
  points.

## References

* [Stacks Project, Tag 01KM](https://stacks.math.columbia.edu/tag/01KM)
* [Stacks Project, Tag 035Z](https://stacks.math.columbia.edu/tag/035Z)

## Tags

group scheme, action, rational point
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace CategoryTheory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G Y T : C} [MonObj G]
  (m : G ⊗ Y ⟶ Y)

private theorem comp_one_whiskerRight (y : T ⟶ 𝟙_ C ⊗ Y) :
    y ≫ η ▷ Y ≫ m = lift (toUnit T ≫ η) (y ≫ snd _ _) ≫ m := by
  rw [← Category.assoc]
  congr 1
  ext1
  · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc,
      toUnit_unique (y ≫ fst _ _) (toUnit T)]
  · simp

private theorem comp_mul_whiskerRight (x : T ⟶ (G ⊗ G) ⊗ Y) :
    x ≫ μ ▷ Y ≫ m =
      lift ((x ≫ fst _ _ ≫ fst _ _) * (x ≫ fst _ _ ≫ snd _ _)) (x ≫ snd _ _) ≫ m := by
  rw [← Category.assoc]
  congr 1
  ext1
  · simp only [Category.assoc, whiskerRight_fst, lift_fst, Hom.mul_def, ← comp_lift, lift_fst_snd,
      Category.id_comp]
  · simp

omit [MonObj G] in
private theorem comp_associator_whiskerLeft (x : T ⟶ (G ⊗ G) ⊗ Y) :
    x ≫ (α_ G G Y).hom ≫ G ◁ m ≫ m =
      lift (x ≫ fst _ _ ≫ fst _ _) (lift (x ≫ fst _ _ ≫ snd _ _) (x ≫ snd _ _) ≫ m) ≫ m := by
  have h : x ≫ (α_ G G Y).hom =
      lift (x ≫ fst _ _ ≫ fst _ _) (lift (x ≫ fst _ _ ≫ snd _ _) (x ≫ snd _ _)) := by
    ext <;> simp
  rw [reassoc_of% h, lift_whiskerLeft_assoc]

end CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Over (Spec (.of k))}

/-- Two morphisms from a reduced scheme locally of finite type over an algebraically closed field to
a separated one are equal if they agree at the rational points. -/
theorem Over.hom_ext_of_points [LocallyOfFiniteType X.hom] [IsReduced X.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, x ≫ f = x ≫ g) : f = g := by
  refine Over.OverMorphism.ext ?_
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
  refine ext_of_apply_eq Y.hom Set.univ isClosed_univ.isLocallyClosed dense_univ (fun x _ hx ↦ ?_)
    ((Over.w f).trans (Over.w g).symm)
  let q : 𝟙_ (Over (Spec (.of k))) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp _ x hx)
  let y : Spec (.of k) := IsLocalRing.closedPoint k
  have hq : q.left y = x := pointOfClosedPoint_apply _ x hx y
  rw [← hq]
  exact congr($(congrArg (fun f : 𝟙_ _ ⟶ Y ↦ f.left) (h q)) y)

/-- The product of two reduced schemes over an algebraically closed field is reduced. -/
theorem Over.isReduced_tensorObj_left [IsReduced X.left] [IsReduced Y.left] :
    IsReduced (X ⊗ Y).left :=
  isReduced_pullback_over_perfectField X.hom Y.hom

/-- Let `G` be a reduced monoid scheme and `Y` a reduced separated scheme, both locally of finite
type over an algebraically closed field.  A morphism `m` from `G ⊗ Y` to `Y` with $1 y = y$ and
$(g h) y = g (h y)$ for the rational points `g`, `h` of `G` and `y` of `Y` is an action. -/
@[implicit_reducible]
def modObjOfPoints {G : Over (Spec (.of k))} [MonObj G] [LocallyOfFiniteType G.hom]
    [IsReduced G.left] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] [IsReduced Y.left]
    (m : G ⊗ Y ⟶ Y) (one : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Y, lift η y ≫ m = y)
    (mul : ∀ (g h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y),
      lift (g * h) y ≫ m = lift g (lift h y ≫ m) ≫ m) : ModObj G Y where
  smul := m
  one_smul := by
    have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of k))) ⊗ Y).hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst (𝟙 _) Y.hom ≫ 𝟙 _))
    have : IsReduced (𝟙_ (Over (Spec (.of k))) ⊗ Y).left :=
      have : IsReduced (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (IsReduced (Spec _))
      Over.isReduced_tensorObj_left
    refine Over.hom_ext_of_points fun y ↦ (comp_one_whiskerRight m y).trans ?_
    rw [toUnit_unit, Category.id_comp, one]
    exact congrArg (y ≫ ·) (leftUnitor_hom Y).symm
  mul_smul := by
    have : IsReduced ((G ⊗ G) ⊗ Y).left :=
      have : IsReduced (G ⊗ G).left := Over.isReduced_tensorObj_left
      Over.isReduced_tensorObj_left
    have : LocallyOfFiniteType (G ⊗ G).hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst G.hom G.hom ≫ G.hom))
    have : LocallyOfFiniteType ((G ⊗ G) ⊗ Y).hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst (G ⊗ G).hom Y.hom ≫ (G ⊗ G).hom))
    exact Over.hom_ext_of_points fun x ↦ (comp_mul_whiskerRight m x).trans
      ((mul _ _ _).trans (comp_associator_whiskerLeft m x).symm)

end AlgebraicGeometry
