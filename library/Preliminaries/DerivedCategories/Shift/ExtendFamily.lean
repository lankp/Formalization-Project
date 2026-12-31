/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.CommShift
public import Preliminaries.HomologicalAlgebra.AdditiveCategories.IdSumFactors

/-!
# Extending a natural family to a transformation that commutes with shifts

Let `F` and `G` be additive functors between preadditive categories with shifts by `ℤ`, both
commuting with the shifts, and let `I` be a class of objects of the source. A family of morphisms
`a X : F X ⟶ G X` for `X` in `I`, natural for the morphisms between objects of `I`, extends to a
natural transformation `F ⟶ G` that commutes with the shifts, under two hypotheses:

* the identity of every object is a finite sum of morphisms factoring through shifts of objects of
  `I`, for instance because every object is a finite direct sum of such shifts;
* for `X`, `Y` in `I` and `n ≠ 0`, one of the groups `Hom(X, Y⟦n⟧)` and `Hom(F X, (G Y)⟦n⟧)` is
  zero.

The component at `X⟦n⟧` is `(a X)⟦n⟧`, conjugated by the isomorphisms `F (X⟦n⟧) ≅ (F X)⟦n⟧` and
`G (X⟦n⟧) ≅ (G X)⟦n⟧`.

The second hypothesis makes the naturality for morphisms of nonzero degree between objects of `I`
automatic. If `F` is the identity and `G` is isomorphic to the shift by `1`, it holds as soon as
`Hom(X, Y⟦n⟧) = 0` for `n < 0` and for `n ≥ 2`, as for coherent sheaves on a smooth curve.

## Main definitions

* `CategoryTheory.Functor.shiftConj`: the conjugate of `x⟦n⟧`.
* `CategoryTheory.NatTrans.ofShiftClosure`: the extension.

## Main results

* `CategoryTheory.NatTrans.ofShiftClosure_app`,
  `CategoryTheory.NatTrans.ofShiftClosure_app_shift`: its components at the objects of `I` and at
  their shifts.
* `CategoryTheory.NatTrans.instCommShiftOfShiftClosure`: it commutes with the shifts.
-/

@[expose] public noncomputable section

/-! ### Conjugating a morphism with the shift isomorphisms -/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] (F G : C ⥤ D) [F.CommShift A]
  [G.CommShift A]

/-- The morphism `F (X⟦n⟧) ⟶ G (X⟦n⟧)` that is `x⟦n⟧` up to the isomorphisms `F (X⟦n⟧) ≅ (F X)⟦n⟧`
and `G (X⟦n⟧) ≅ (G X)⟦n⟧`. -/
def Functor.shiftConj {X : C} (x : F.obj X ⟶ G.obj X) (n : A) : F.obj (X⟦n⟧) ⟶ G.obj (X⟦n⟧) :=
  (F.commShiftIso n).hom.app X ≫ x⟦n⟧' ≫ (G.commShiftIso n).inv.app X

variable {F G}

/-- If `x : F X ⟶ G X` and `y : F Y ⟶ G Y` are compatible with a morphism `f : X ⟶ Y`, then the
morphisms `F (X⟦n⟧) ⟶ G (X⟦n⟧)` and `F (Y⟦n⟧) ⟶ G (Y⟦n⟧)` that are their shifts are compatible with
`f⟦n⟧`. -/
theorem Functor.map_shift_comp_shiftConj {X Y : C} {x : F.obj X ⟶ G.obj X}
    {y : F.obj Y ⟶ G.obj Y} {f : X ⟶ Y} (h : F.map f ≫ y = x ≫ G.map f) (n : A) :
    F.map (f⟦n⟧') ≫ shiftConj F G y n = shiftConj F G x n ≫ G.map (f⟦n⟧') := by
  have h' := congr_arg (fun g ↦ g⟦n⟧') h
  simp only [Functor.map_comp] at h'
  simp only [shiftConj, Category.assoc, F.commShiftIso_hom_naturality_assoc, reassoc_of% h',
    G.commShiftIso_inv_naturality]

private theorem Functor.map_shiftFunctorAdd_comp_shiftConj {X : C} (x : F.obj X ⟶ G.obj X)
    (a b : A) :
    F.map ((shiftFunctorAdd C a b).hom.app X) ≫ shiftConj F G (shiftConj F G x a) b =
      shiftConj F G x (a + b) ≫ G.map ((shiftFunctorAdd C a b).hom.app X) := by
  simp only [shiftConj, Functor.commShiftIso_add, Functor.CommShift.isoAdd_hom_app,
    Functor.CommShift.isoAdd_inv_app, Category.assoc, Functor.map_comp]
  simp [← Functor.map_comp_assoc, ← Functor.map_comp]

private theorem Functor.map_shiftFunctorZero_comp_shiftConj {X : C} (x : F.obj X ⟶ G.obj X) :
    F.map ((shiftFunctorZero C A).inv.app X) ≫ shiftConj F G x (0 : A) =
      x ≫ G.map ((shiftFunctorZero C A).inv.app X) := by
  simp [shiftConj, Functor.commShiftIso_zero, ← Functor.map_comp_assoc]

end CategoryTheory

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [HasShift C ℤ]
  [HasShift D ℤ]

/-- `Hom(X⟦m⟧, Y⟦n⟧)` has at most one element if `Hom(X, Y⟦n - m⟧)` does. -/
theorem subsingleton_shift_hom_shift {X Y : C} (m n : ℤ) (h : Subsingleton (X ⟶ Y⟦n - m⟧)) :
    Subsingleton (X⟦m⟧ ⟶ Y⟦n⟧) :=
  ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C m)).homEquiv.trans
    ((shiftFunctorAdd' C (n - m) m n (by lia)).symm.app Y).homToEquiv).symm.subsingleton

namespace NatTrans

variable [Preadditive C] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]
  [F.CommShift ℤ] [G.CommShift ℤ] {I : ObjectProperty C} {a : ∀ X, I X → (F.obj X ⟶ G.obj X)}
  (ha : ∀ ⦃X Y : C⦄ (hX : I X) (hY : I Y) (f : X ⟶ Y), F.map f ≫ a Y hY = a X hX ≫ G.map f)
  (hn : ∀ ⦃X Y : C⦄, I X → I Y → ∀ n : ℤ, n ≠ 0 →
    Subsingleton (X ⟶ Y⟦n⟧) ∨ Subsingleton (F.obj X ⟶ (G.obj Y)⟦n⟧))

include ha hn in
/-- The components on the shifts of the objects of `I` are natural. -/
theorem map_comp_shiftConj {X Y : C} (hX : I X) (hY : I Y) {m n : ℤ} (f : X⟦m⟧ ⟶ Y⟦n⟧) :
    F.map f ≫ Functor.shiftConj F G (a Y hY) n =
      Functor.shiftConj F G (a X hX) m ≫ G.map f := by
  by_cases h : m = n
  · subst h
    obtain ⟨g, rfl⟩ := (shiftFunctor C m).map_surjective f
    exact Functor.map_shift_comp_shiftConj (ha hX hY g) m
  · rcases hn hX hY (n - m) (by lia) with h' | h'
    · have := subsingleton_shift_hom_shift m n h'
      rw [Subsingleton.elim f 0, F.map_zero, G.map_zero, Limits.zero_comp, Limits.comp_zero]
    · have := subsingleton_shift_hom_shift m n h'
      rw [← cancel_epi ((F.commShiftIso m).inv.app X), ← cancel_mono ((G.commShiftIso n).hom.app Y)]
      exact Subsingleton.elim (α := (F.obj X)⟦m⟧ ⟶ (G.obj Y)⟦n⟧) _ _

/-- The component at an object isomorphic to a shift of an object of `I`. -/
private def shiftClosureApp (a : ∀ X, I X → (F.obj X ⟶ G.obj X)) (X : C) (hX : I.shiftClosure ℤ X) :
    F.obj X ⟶ G.obj X :=
  F.map hX.choose_spec.choose_spec.choose.hom ≫
    Functor.shiftConj F G (a _ hX.choose_spec.choose_spec.choose_spec) hX.choose_spec.choose ≫
      G.map hX.choose_spec.choose_spec.choose.inv

include ha hn in
private theorem shiftClosureApp_eq {X Y : C} (hX : I.shiftClosure ℤ X) (hY : I Y) {n : ℤ}
    (e : X ≅ Y⟦n⟧) :
    shiftClosureApp a X hX = F.map e.hom ≫ Functor.shiftConj F G (a Y hY) n ≫ G.map e.inv := by
  have h := map_comp_shiftConj ha hn hX.choose_spec.choose_spec.choose_spec hY
    (hX.choose_spec.choose_spec.choose.inv ≫ e.hom)
  rw [← cancel_epi (F.map hX.choose_spec.choose_spec.choose.inv), ← cancel_mono (G.map e.hom)]
  simp only [F.map_comp, G.map_comp, Category.assoc] at h
  simp only [shiftClosureApp, Category.assoc, Iso.inv_hom_id_map, Category.comp_id, h,
    Iso.inv_hom_id_map_assoc]

include ha hn in
private theorem map_comp_shiftClosureApp ⦃X Y : C⦄ (hX : I.shiftClosure ℤ X)
    (hY : I.shiftClosure ℤ Y) (f : X ⟶ Y) :
    F.map f ≫ shiftClosureApp a Y hY = shiftClosureApp a X hX ≫ G.map f := by
  obtain ⟨X', m, e, hX'⟩ := id hX
  obtain ⟨Y', n, e', hY'⟩ := id hY
  rw [shiftClosureApp_eq ha hn hX hX' e, shiftClosureApp_eq ha hn hY hY' e']
  have h := map_comp_shiftConj ha hn hX' hY' (e.inv ≫ f ≫ e'.hom)
  rw [← cancel_epi (F.map e.inv), ← cancel_mono (G.map e'.hom)]
  simp only [F.map_comp, G.map_comp, Category.assoc] at h
  simp only [Category.assoc, Iso.inv_hom_id_map, Category.comp_id, h, Iso.inv_hom_id_map_assoc]

variable (hP : ∀ X, (I.shiftClosure ℤ).IdSumFactors X)

/-- **A natural family on `I` extends to a natural transformation that commutes with the shifts.**
Every object of `C` is, up to finite sums, made of shifts of objects of `I`, and the morphisms of
nonzero degree between objects of `I` impose no condition. -/
@[no_expose] def ofShiftClosure : F ⟶ G :=
  ofIdSumFactors (shiftClosureApp a) (map_comp_shiftClosureApp ha hn) hP

/-- The transformation `F ⟶ G` that extends a natural family `a` on the class `I` has at the shift
`X⟦n⟧` of an object `X` of `I` the component `(a X)⟦n⟧`, up to the isomorphisms
`F (X⟦n⟧) ≅ (F X)⟦n⟧` and `G (X⟦n⟧) ≅ (G X)⟦n⟧`. -/
theorem ofShiftClosure_app_shift {X : C} (hX : I X) (n : ℤ) :
    (ofShiftClosure ha hn hP).app (X⟦n⟧) = Functor.shiftConj F G (a X hX) n := by
  have h : I.shiftClosure ℤ (X⟦n⟧) := (I.shiftClosure ℤ).le_shift n _ (I.le_shiftClosure _ hX)
  rw [ofShiftClosure, ofIdSumFactors_app _ _ _ _ h,
    shiftClosureApp_eq ha hn _ hX (Iso.refl _)]
  simp

/-- The transformation `F ⟶ G` that extends a natural family `a` on the class `I` has the component
`a X` at every object `X` of `I`. -/
@[simp]
theorem ofShiftClosure_app {X : C} (hX : I X) : (ofShiftClosure ha hn hP).app X = a X hX := by
  rw [← cancel_mono (G.map ((shiftFunctorZero C ℤ).inv.app X)), ← NatTrans.naturality,
    ← Functor.map_shiftFunctorZero_comp_shiftConj]
  exact congr_arg _ (ofShiftClosure_app_shift ha hn hP hX 0)

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The component at `X⟦n⟧` is the shift of the component at `X`. -/
theorem shiftConj_ofShiftClosure_app (X : C) (n : ℤ) :
    Functor.shiftConj F G ((ofShiftClosure ha hn hP).app X) n =
      (ofShiftClosure ha hn hP).app (X⟦n⟧) := by
  refine hom_ext_of_idSumFactors (F := shiftFunctor C n ⋙ F) (hP X) fun Z ⟨Y, m, e, hY⟩ j ↦ ?_
  have hj := Functor.map_shift_comp_shiftConj ((ofShiftClosure ha hn hP).naturality (e.inv ≫ j)) n
  have key : Functor.shiftConj F G ((ofShiftClosure ha hn hP).app (Y⟦m⟧)) n =
      (ofShiftClosure ha hn hP).app (Y⟦m⟧⟦n⟧) := by
    have h := (ofShiftClosure ha hn hP).naturality ((shiftFunctorAdd C m n).hom.app Y)
    rw [ofShiftClosure_app_shift ha hn hP hY (m + n)] at h
    rw [← cancel_epi (F.map ((shiftFunctorAdd C m n).hom.app Y)),
      ofShiftClosure_app_shift ha hn hP hY m]
    exact (Functor.map_shiftFunctorAdd_comp_shiftConj (a Y hY) m n).trans h.symm
  rw [key, ← NatTrans.naturality] at hj
  have he : j = e.hom ≫ e.inv ≫ j := by simp
  rw [he, Functor.comp_map, Functor.map_comp, F.map_comp, Category.assoc, Category.assoc, hj]

instance instCommShiftOfShiftClosure : NatTrans.CommShift (ofShiftClosure ha hn hP) ℤ where
  shift_comm n := by
    ext X
    have h := shiftConj_ofShiftClosure_app ha hn hP X n
    simp only [Functor.shiftConj] at h
    simp [← h]

end NatTrans

end CategoryTheory
