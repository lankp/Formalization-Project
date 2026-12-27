/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import StacksFrontier.CategoryTheory.PullbackData.LimitHomSystem

/-!
# Operations on directed systems with a cone

AxiomMath's `LimitSystem b J` is a directed system of objects over `b`, indexed by a preorder `J`,
with a cone over it.  This file constructs the image of a system under a functor, its base change
along a morphism `b' ⟶ b`, and the system of the stages above a stage `i`, read over that stage.

## Main definitions

* `CategoryTheory.PullbackData.LimitSystem.map`: the image under a functor.
* `CategoryTheory.PullbackData.LimitSystem.baseChange`: the base change.
* `CategoryTheory.PullbackData.LimitSystem.above`: the stages above a stage.

* `CategoryTheory.PullbackData.LimitSystem.functor`: the system as a functor on `Jᵒᵖ`.
* `CategoryTheory.PullbackData.LimitSystem.cone`: its cone.

## Main results

* `CategoryTheory.PullbackData.LimitSystem.IsColim.exists_pull_map_eq`: a morphism over the vertex
  comes from a stage.
* `CategoryTheory.PullbackData.LimitSystem.isPullback_baseChange_transition` and
  `CategoryTheory.PullbackData.LimitSystem.isPullback_baseChange_proj`: the transition morphisms and
  projections of the base change are base changes of those of the system.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

directed system, limit, base change
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.PullbackData.LimitSystem

universe v u w

variable {A : Type u} [Category.{v} A] {b : A} {J : Type w} [Preorder J] (S : LimitSystem b J)

/-- The image of a directed system with a cone under a functor. -/
@[simps]
def map {A' : Type*} [Category* A'] (F : A ⥤ A') : LimitSystem (F.obj b) J where
  stage j := F.obj (S.stage j)
  toBase j := F.map (S.toBase j)
  transition h := F.map (S.transition h)
  transition_toBase h := by rw [← F.map_comp, S.transition_toBase]
  transition_comp h h' := by rw [← F.map_comp, S.transition_comp]
  limit := F.obj S.limit
  limitToBase := F.map S.limitToBase
  proj j := F.map (S.proj j)
  proj_toBase j := by rw [← F.map_comp, S.proj_toBase]
  proj_transition h := by rw [← F.map_comp, S.proj_transition]

/-- The stages above the stage `i`, as a system over that stage. -/
@[simps]
def above (i : J) : LimitSystem (S.stage i) {j // i ≤ j} where
  stage j := S.stage j
  toBase j := S.transition j.2
  transition h := S.transition h
  transition_toBase _ := S.transition_comp _ _
  transition_comp _ _ := S.transition_comp _ _
  limit := S.limit
  limitToBase := S.proj i
  proj j := S.proj j
  proj_toBase j := S.proj_transition j.2
  proj_transition h := S.proj_transition h

/-- A directed system whose transition morphisms from a stage to itself are the identities, as a
functor. -/
@[simps]
def functor (h₀ : ∀ j, S.transition (le_refl j) = 𝟙 _) : Jᵒᵖ ⥤ A where
  obj j := S.stage j.unop
  map h := S.transition h.unop.le
  map_id j := h₀ j.unop
  map_comp h h' := (S.transition_comp h'.unop.le h.unop.le).symm

/-- The cone over a directed system, as a cone over the functor. -/
@[simps]
def cone (h₀ : ∀ j, S.transition (le_refl j) = 𝟙 _) : Cone (S.functor h₀) where
  pt := S.limit
  π.app j := S.proj j.unop
  π.naturality _ _ h := (Category.id_comp _).trans (S.proj_transition h.unop.le).symm

/-- If the morphisms over the vertex are the filtered colimit of the morphisms over the stages above
`i`, then a morphism over the vertex is, up to the comparison isomorphisms, the pullback of a
morphism over a stage `j ≥ i`. -/
theorem IsColim.exists_pull_map_eq {D : A → Type*} [∀ a, Category* (D a)] {P : PullbackData A D}
    {i : J} {X Y : D (S.stage i)} (h : (S.above i).IsColim P X Y)
    (φ : (P.pull (S.proj i)).obj X ⟶ (P.pull (S.proj i)).obj Y) :
    ∃ (j : J) (hij : i ≤ j) (d : (P.pull (S.transition hij)).obj X ⟶
        (P.pull (S.transition hij)).obj Y),
      (P.triangle (S.proj_transition hij)).hom.app X ≫ (P.pull (S.proj j)).map d ≫
        (P.triangle (S.proj_transition hij)).inv.app Y = φ :=
  let ⟨j, d, hd⟩ := h.exists_stage φ
  ⟨j, j.2, d, hd⟩

variable [HasPullbacks A] {b' : A} (f : b' ⟶ b)

/-- The base change of a directed system with a cone along `f : b' ⟶ b`: the stages are the fibre
products `b' ×_b T_j`. -/
@[simps]
def baseChange : LimitSystem b' J where
  stage j := pullback f (S.toBase j)
  toBase j := pullback.fst _ _
  transition h := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S.transition h)
    (by rw [Category.assoc, S.transition_toBase, pullback.condition])
  transition_toBase h := pullback.lift_fst _ _ _
  transition_comp h h' := by
    apply pullback.hom_ext <;> simp [S.transition_comp]
  limit := pullback f S.limitToBase
  limitToBase := pullback.fst _ _
  proj j := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S.proj j)
    (by rw [Category.assoc, S.proj_toBase, pullback.condition])
  proj_toBase j := pullback.lift_fst _ _ _
  proj_transition h := by
    apply pullback.hom_ext <;> simp [S.proj_transition]

/-- If the transition morphisms from the stages to themselves are the identities, then so are those
of the base change. -/
theorem baseChange_transition_self (h₀ : ∀ j, S.transition (le_refl j) = 𝟙 _) (j : J) :
    (S.baseChange f).transition (le_refl j) = 𝟙 _ :=
  pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
    ((pullback.lift_snd _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) (h₀ j)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

omit [HasPullbacks A] in
private theorem isPullback_congr {W X Y Z : A} {a a' : W ⟶ X} {c : W ⟶ Y} {f : X ⟶ Z}
    {d d' : Y ⟶ Z} (h : IsPullback a c f d) (ha : a' = a) (hd : d' = d) : IsPullback a' c f d' := by
  rwa [ha, hd]

/-- The square of a transition morphism of the base change and that of the system is cartesian. -/
theorem isPullback_baseChange_transition {i j : J} (h : i ≤ j) :
    IsPullback ((S.baseChange f).transition h) (pullback.snd f (S.toBase j))
      (pullback.snd f (S.toBase i)) (S.transition h) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback f (S.toBase i))
  exact isPullback_congr (.of_hasPullback f (S.toBase j)) ((S.baseChange f).transition_toBase h)
    (S.transition_toBase h)

/-- The square of a projection of the base change and that of the system is cartesian. -/
theorem isPullback_baseChange_proj (j : J) :
    IsPullback ((S.baseChange f).proj j) (pullback.snd f S.limitToBase)
      (pullback.snd f (S.toBase j)) (S.proj j) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback f (S.toBase j))
  exact isPullback_congr (.of_hasPullback f S.limitToBase) ((S.baseChange f).proj_toBase j)
    (S.proj_toBase j)

end CategoryTheory.PullbackData.LimitSystem
