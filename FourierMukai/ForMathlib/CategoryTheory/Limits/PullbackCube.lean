/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The base change of a cartesian square

Let `W = X ×_Z Y` be a cartesian square and `T ⟶ Z` a morphism.  The squares over `T` obtained by
base change form a cube with the given square; `CategoryTheory.IsPullback.exists_cube` lists the
cartesian squares among its faces, for a base change of `X ⟶ Z` which is given as a composite.

## Main results

* `CategoryTheory.IsPullback.exists_cube`: the cube, with the factorization pulled back.

* `CategoryTheory.IsPullback.exists_isPullback_baseChange`: the base change of a cartesian square,
  for given base changes of its sides.

* `CategoryTheory.IsPullback.exists_cube_of_factorizations`: the base change along `Y ⟶ Z` of a
  commutative square over `X ⟶ Z` and of a subobject on which it is cartesian.

## Tags

pullback, base change, cube
-/

public section

namespace CategoryTheory.IsPullback

open Limits

/-- **The base change of a cartesian square along a morphism with a factorization**: let
`W = X ×_Z Y`, let `r : U ⟶ W`, and let `j ≫ q : X₁ ⟶ P ⟶ T` be the base change of `g : X ⟶ Z`
along `t : T ⟶ Z`.  Then the base change `i ≫ p : W₁ ⟶ Q ⟶ Y₁` of `f` along `Y₁ = T ×_Z Y ⟶ Y` is
also the base change of `j ≫ q` along `Y₁ ⟶ T`, factor by factor, and `W₁ = X₁ ×_X W`; put
`U₁ = U ×_W W₁`. -/
theorem exists_cube {C : Type*} [Category* C] [HasPullbacks C]
    {U W X Y Z T X₁ P : C} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} (r : U ⟶ W)
    (sq : IsPullback u f g v) {t : T ⟶ Z} {tX : X₁ ⟶ X} {j : X₁ ⟶ P} {q : P ⟶ T}
    (sqt' : IsPullback tX (j ≫ q) g t) :
    ∃ (U₁ W₁ Q Y₁ : C) (r₁ : U₁ ⟶ W₁) (u₁ : W₁ ⟶ X₁) (i : W₁ ⟶ Q) (w : Q ⟶ P) (p : Q ⟶ Y₁)
      (v₁ : Y₁ ⟶ T) (tY : Y₁ ⟶ Y) (tW : W₁ ⟶ W) (tU : U₁ ⟶ U),
      IsPullback u₁ i j w ∧ IsPullback w p q v₁ ∧ IsPullback v₁ tY t v ∧
        IsPullback tW (i ≫ p) f tY ∧ IsPullback u₁ tW tX u ∧ IsPullback tU r₁ r tW := by
  have sqv := IsPullback.of_hasPullback t v
  have sqb := IsPullback.of_hasPullback q (pullback.fst t v)
  have sqt := IsPullback.of_hasPullback j (pullback.fst q (pullback.fst t v))
  have sq₁ := sqt.paste_vert sqb
  have h₁ := sq₁.paste_horiz sqt'
  rw [sqv.w] at h₁
  have h₂ := sq₁.paste_vert sqv
  let tW := sq.lift _ _ (h₁.w.trans (Category.assoc _ _ _).symm)
  have hu : tW ≫ u = _ := sq.lift_fst _ _ _
  have hf : tW ≫ f = _ := sq.lift_snd _ _ _
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, tW, _, sqt, sqb, sqv, ?_, ?_,
    IsPullback.of_hasPullback r tW⟩
  · rw [← hu] at h₁
    exact h₁.of_right hf sq
  · rw [← hf, ← sqt'.w] at h₂
    exact h₂.of_bot hu.symm sq

/-- **The base change of a cartesian square along a morphism**: let `P = X ×_Z Y` be a cartesian
square, `X₁ = X ×_Z T` and `Y₁ = Y ×_Z T` the base changes along `t : T ⟶ Z`, and
`P₁ = P ×_Y Y₁`.  Then `P₁ = X₁ ×_T Y₁`, over a morphism `P₁ ⟶ X₁` that lies over `P ⟶ X`. -/
theorem exists_isPullback_baseChange {C : Type*} [Category* C]
    {P X Y Z T X₁ Y₁ P₁ : C} {a : P ⟶ X} {b : P ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z} {t : T ⟶ Z}
    {s : X₁ ⟶ X} {p₁ : X₁ ⟶ T} {r : Y₁ ⟶ Y} {q₁ : Y₁ ⟶ T} {g : P₁ ⟶ P} {b₁ : P₁ ⟶ Y₁}
    (sq : IsPullback a b p q) (sqX : IsPullback s p₁ p t) (sqY : IsPullback r q₁ q t)
    (sqP : IsPullback g b₁ b r) :
    ∃ a₁ : P₁ ⟶ X₁, a₁ ≫ s = g ≫ a ∧ IsPullback a₁ b₁ p₁ q₁ := by
  have h := sqP.paste_horiz sq
  rw [sqY.w] at h
  have w := h.w.trans (Category.assoc _ _ _).symm
  refine ⟨sqX.lift _ _ w, sqX.lift_fst _ _ w, IsPullback.of_right ?_ (sqX.lift_snd _ _ w) sqX⟩
  rwa [sqX.lift_fst]

/-- **The base change of a commutative square over a morphism**: let `W = X ×_Z Y`, let
`g' : X₂ ⟶ X₁` lie over `g : X ⟶ Z`, that is `g' ≫ q = q' ≫ g`, and let `i₀ : V ⟶ X₂` satisfy
`V = X₂ ×_{X₁} V`.  Put `W₂ = X₂ ×_X W`, `W₁ = X₁ ×_Z Y` and `V' = V ×_{X₂} W₂`.  Then
`W₂ = X₂ ×_{X₁} W₁`, over a morphism `f' : W₂ ⟶ W₁` which lies over `f : W ⟶ Y`, and
`V' = W₂ ×_{W₁} V'`. -/
theorem exists_cube_of_factorizations {C : Type*} [Category* C] [HasPullbacks C]
    {V W X Y Z X₂ X₁ : C} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}
    (sq : IsPullback u f g v) {g' : X₂ ⟶ X₁} {q : X₁ ⟶ Z} {q' : X₂ ⟶ X} (hc : g' ≫ q = q' ≫ g)
    {i₀ : V ⟶ X₂} (sqV : IsPullback i₀ (𝟙 V) g' (i₀ ≫ g')) :
    ∃ (W₂ W₁ V' : C) (u₂ : W₂ ⟶ X₂) (u₁ : W₁ ⟶ X₁) (f' : W₂ ⟶ W₁) (p : W₁ ⟶ Y) (p' : W₂ ⟶ W)
      (i : V' ⟶ W₂) (b : V' ⟶ V),
      IsPullback u₂ p' q' u ∧ IsPullback u₂ f' g' u₁ ∧ IsPullback u₁ p q v ∧ f' ≫ p = p' ≫ f ∧
        IsPullback b i i₀ u₂ ∧ IsPullback i (𝟙 V') f' (i ≫ f') := by
  have sq₁ := IsPullback.of_hasPullback q' u
  have sq₄ := IsPullback.of_hasPullback q v
  have sqb := IsPullback.of_hasPullback i₀ (pullback.fst q' u)
  have h := sq₁.paste_vert sq
  rw [← hc] at h
  let f' := sq₄.lift _ _ ((Category.assoc _ _ _).trans h.w)
  have hf : f' ≫ _ = _ := sq₄.lift_snd _ _ _
  have hu : f' ≫ _ = _ := sq₄.lift_fst _ _ _
  have sq₃ : IsPullback (pullback.fst q' u) f' g' (pullback.fst q v) := by
    rw [← hf] at h
    exact h.of_bot hu.symm sq₄
  refine ⟨_, _, _, _, _, f', _, _, _, _, sq₁, sq₃, sq₄, hf, sqb, ⟨by simp⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ ?_) (fun s ↦ Category.comp_id _)
    fun s m _ hm ↦ (Category.comp_id m).symm.trans hm
  have hs := s.condition
  refine sq₃.hom_ext ?_ ((Category.assoc _ _ _).trans hs.symm)
  have hs' : (s.fst ≫ pullback.fst q' u) ≫ g' =
      (s.snd ≫ pullback.fst i₀ (pullback.fst q' u)) ≫ i₀ ≫ g' := by
    rw [Category.assoc, sq₃.w, reassoc_of% hs, ← sq₃.w, Category.assoc, sqb.w_assoc]
  have h₁ := sqV.lift_fst _ _ hs'
  have h₂ := sqV.lift_snd _ _ hs'
  rw [Category.comp_id] at h₂
  rw [← h₁, h₂, Category.assoc, Category.assoc, sqb.w]

end CategoryTheory.IsPullback
