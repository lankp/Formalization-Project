/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Commutations with shifts by the integers

A structure `F.CommShift A` on a functor `F` is the family of its isomorphisms
`F.commShiftIso a`, so two such structures with the same isomorphisms are equal.  For shifts by
`ℤ` the isomorphism of degree `1` determines the structure, and every isomorphism in degree `1`
extends to one: a commutation with the shifts by `ℤ` is an isomorphism `F(X⟦1⟧) ≅ F(X)⟦1⟧`, natural
in `X`.

## Main definitions

* `CategoryTheory.Functor.CommShift.ofOne`: the `CommShift` structure for shifts by `ℤ` with a given
  isomorphism in degree `1`.
* `CategoryTheory.Functor.CommShift.equivOfOne`: the bijection between the `CommShift` structures
  for shifts by `ℤ` and the isomorphisms in degree `1`.

## Main results

* `CategoryTheory.shiftComm_inv_eq`: the inverse of the exchange of two shifts, as a component of
  `shiftFunctorComm`.
* `CategoryTheory.Functor.map_shift_map`: the value of a functor commuting with the shifts at a
  shifted morphism.
* `CategoryTheory.Functor.CommShift.ext`: a `CommShift` structure is determined by its
  isomorphisms.
* `CategoryTheory.Functor.CommShift.isoAdd'_left_injective`: when the shift by `b` on the
  target is faithful, the isomorphism in degree `a + b` and that in degree `b` determine that in
  degree `a`.
* `CategoryTheory.Functor.CommShift.ext_of_one`: a `CommShift` structure for shifts by `ℤ` is
  determined by its isomorphism in degree `1`.
* `CategoryTheory.Functor.CommShift.ofOne_commShiftIso_one`: the isomorphism in degree `1` of
  `ofOne ξ` is `ξ`.
-/

@[expose] public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- The inverse of the exchange `X⟦m⟧⟦n⟧ ≅ X⟦n⟧⟦m⟧` of two shifts, as a component of the
natural isomorphism `shiftFunctorComm`. -/
lemma shiftComm_inv_eq {A : Type*} [AddCommMonoid A] [HasShift C A] (X : C) (m n : A) :
    (shiftComm X m n).inv = (shiftFunctorComm C n m).hom.app X := by
  rw [shiftComm, Iso.app_inv, ← Iso.symm_hom, shiftFunctorComm_symm]

/-- A functor `F` commuting with the shifts maps `f⟦a⟧'` to the conjugate of `(F.map f)⟦a⟧'` by
the commutation isomorphisms. -/
lemma Functor.map_shift_map {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] (F : C ⥤ D)
    [F.CommShift A] {X Y : C} (f : X ⟶ Y) (a : A) :
    F.map (f⟦a⟧') =
      (F.commShiftIso a).hom.app X ≫ (F.map f)⟦a⟧' ≫ (F.commShiftIso a).inv.app Y := by
  simp

namespace Functor.CommShift

variable {F : C ⥤ D}

/-- Two commutations of a functor with the shifts are equal if their isomorphisms are. -/
protected lemma ext {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    {i₁ i₂ : F.CommShift A} (h : ∀ a : A, i₁.commShiftIso a = i₂.commShiftIso a) : i₁ = i₂ := by
  cases i₁
  cases i₂
  congr 1
  funext a
  exact h a

/-- When the shift by `b` on the target is faithful (for instance for shifts by a group), the
commutation isomorphism of degree `c = a + b` built from those of degrees `a` and `b` determines
that of degree `a`. -/
lemma isoAdd'_left_injective {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] {a b c : A}
    [(shiftFunctor D b).Faithful] (h : a + b = c)
    (e₂ : shiftFunctor C b ⋙ F ≅ F ⋙ shiftFunctor D b) :
    Function.Injective fun e₁ : shiftFunctor C a ⋙ F ≅ F ⋙ shiftFunctor D a ↦
      isoAdd' h e₁ e₂ := by
  intro e₁ e₁' he
  ext X
  have hX := congr(($he).hom.app X)
  simp only [isoAdd'_hom_app] at hX
  rw [cancel_epi, cancel_epi, cancel_mono] at hX
  exact (shiftFunctor D b).map_injective hX

/-- A commutation of a functor with the shifts by `ℤ` is determined by its isomorphism in
degree `1`. -/
lemma ext_of_one [HasShift C ℤ] [HasShift D ℤ] {i₁ i₂ : F.CommShift ℤ}
    (h : i₁.commShiftIso 1 = i₂.commShiftIso 1) : i₁ = i₂ := by
  refine CommShift.ext fun n ↦ ?_
  induction n with
  | zero => exact i₁.commShiftIso_zero.trans i₂.commShiftIso_zero.symm
  | succ n ih => rw [i₁.commShiftIso_add, i₂.commShiftIso_add, ih, h]
  | pred n ih =>
    refine isoAdd'_left_injective (sub_add_cancel (-(n : ℤ)) 1) (i₁.commShiftIso 1) ?_
    have h₁ := letI := i₁; F.commShiftIso_add' (sub_add_cancel (-(n : ℤ)) 1)
    have h₂ := letI := i₂; F.commShiftIso_add' (sub_add_cancel (-(n : ℤ)) 1)
    exact h₁.symm.trans (ih.trans (h₂.trans (by rw [h])))

/-- When the shift by `b` on the target is fully faithful, the commutation isomorphism of degree
`a` obtained from those of degrees `c = a + b` and `b`: the one from which `isoAdd'` builds the
given isomorphism of degree `c` (`isoAdd'_isoSub'`). -/
noncomputable def isoSub' {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] {a b c : A}
    [(shiftFunctor D b).Full] [(shiftFunctor D b).Faithful] (h : a + b = c)
    (e : shiftFunctor C c ⋙ F ≅ F ⋙ shiftFunctor D c)
    (e₂ : shiftFunctor C b ⋙ F ≅ F ⋙ shiftFunctor D b) :
    shiftFunctor C a ⋙ F ≅ F ⋙ shiftFunctor D a :=
  ((FullyFaithful.ofFullyFaithful (shiftFunctor D b)).whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ e₂.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (shiftFunctorAdd' C _ _ _ h).symm F ≪≫ e ≪≫
        isoWhiskerLeft _ (shiftFunctorAdd' D _ _ _ h) ≪≫ (Functor.associator _ _ _).symm)

/-- Let the shift by `b` on the target be fully faithful and `c = a + b`. The commutation
isomorphism of degree `c` built from `isoSub' h e e₂` in degree `a` and `e₂` in degree `b` is the
given isomorphism `e`. -/
@[simp]
lemma isoAdd'_isoSub' {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] {a b c : A}
    [(shiftFunctor D b).Full] [(shiftFunctor D b).Faithful] (h : a + b = c)
    (e : shiftFunctor C c ⋙ F ≅ F ⋙ shiftFunctor D c)
    (e₂ : shiftFunctor C b ⋙ F ≅ F ⋙ shiftFunctor D b) :
    isoAdd' h (isoSub' h e e₂) e₂ = e := by
  ext X
  have hX : (shiftFunctor D b).map ((isoSub' h e e₂).hom.app X) =
      e₂.inv.app (X⟦a⟧) ≫ F.map ((shiftFunctorAdd' C a b c h).inv.app X) ≫ e.hom.app X ≫
        (shiftFunctorAdd' D a b c h).hom.app (F.obj X) := by
    refine (congr_app (((FullyFaithful.ofFullyFaithful
      (shiftFunctor D b)).whiskeringRight C).map_preimage _) X).trans ?_
    simp
  simp [hX, ← F.map_comp_assoc]

section OfOne

variable [HasShift C ℤ] [HasShift D ℤ]

/-- The isomorphism of degree `n` of the commutation with the shifts by `ℤ` built from an
isomorphism `ξ` in degree `1`. -/
noncomputable def isoOfOne (ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ)) (n : ℤ) :
    shiftFunctor C n ⋙ F ≅ F ⋙ shiftFunctor D n :=
  Int.inductionOn' n 0 (isoZero F ℤ) (fun _ _ e ↦ isoAdd' rfl e ξ)
    fun k _ e ↦ isoSub' (sub_add_cancel k 1) e ξ

variable (ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ))

/-- The isomorphism of degree `0` built from an isomorphism `ξ` in degree `1` is the canonical one,
given by the isomorphisms of the shifts by `0` with the identity functors. -/
lemma isoOfOne_zero : isoOfOne ξ 0 = isoZero F ℤ :=
  Int.inductionOn'_self

/-- The isomorphism of degree `a + 1` built from an isomorphism `ξ` in degree `1` is composed of the
one of degree `a` and of `ξ`, for every integer `a`. -/
lemma isoOfOne_add_one {a b : ℤ} (h : a + 1 = b) :
    isoOfOne ξ b = isoAdd' h (isoOfOne ξ a) ξ := by
  obtain ha | ha := le_or_gt 0 a
  · subst h
    exact Int.inductionOn'_add_one ha
  · obtain rfl : a = b - 1 := by lia
    have h' : isoOfOne ξ (b - 1) = isoSub' (sub_add_cancel b 1) (isoOfOne ξ b) ξ :=
      Int.inductionOn'_sub_one (by lia)
    rw [h', isoAdd'_isoSub']

/-- The isomorphism of degree `1` built from an isomorphism `ξ` in degree `1` is `ξ`. -/
lemma isoOfOne_one : isoOfOne ξ 1 = ξ := by
  rw [isoOfOne_add_one ξ (zero_add 1), isoOfOne_zero, isoZero_isoAdd'_]

/-- The isomorphisms built from an isomorphism `ξ` in degree `1` are additive in the degree: the one
of degree `a + b` is composed of those of degrees `a` and `b`, for all integers `a` and `b`. -/
lemma isoOfOne_add {a b c : ℤ} (h : a + b = c) :
    isoOfOne ξ c = isoAdd' h (isoOfOne ξ a) (isoOfOne ξ b) := by
  induction b generalizing c with
  | zero =>
    obtain rfl : a = c := by simpa using h
    exact (isoAdd'_isoZero _).symm.trans (by rw [isoOfOne_zero])
  | succ n ih =>
    rw [isoOfOne_add_one ξ (show a + n + 1 = c by lia), ih rfl,
      isoAdd'_assoc _ _ _ rfl rfl (by lia), ← isoOfOne_add_one ξ rfl]
  | pred n ih =>
    refine isoAdd'_left_injective (show c + 1 = a + -(n : ℤ) by lia) ξ ?_
    dsimp only
    rw [← isoOfOne_add_one, ih rfl, isoAdd'_assoc _ _ _ h (sub_add_cancel _ 1) (by lia),
      ← isoOfOne_add_one]

/-- **A functor which commutes with the shift by `1` commutes with the shifts by `ℤ`**: the
commutation with the shifts by `ℤ` whose isomorphism in degree `1` is the given one
(`ofOne_commShiftIso_one`). It is the only one, by `CommShift.ext_of_one`. -/
@[instance_reducible]
noncomputable def ofOne : F.CommShift ℤ where
  commShiftIso := isoOfOne ξ
  commShiftIso_zero := isoOfOne_zero ξ
  commShiftIso_add _ _ := isoOfOne_add ξ rfl

/-- The commutation of a functor with the shifts by `ℤ` built from an isomorphism `ξ` in degree `1`
has `ξ` as its isomorphism of degree `1`. -/
@[simp]
lemma ofOne_commShiftIso_one : (ofOne ξ).commShiftIso 1 = ξ :=
  isoOfOne_one ξ

variable (F) in
/-- **Commutations of a functor with the shifts by `ℤ` are isomorphisms in degree `1`.** -/
@[simps]
noncomputable def equivOfOne :
    F.CommShift ℤ ≃ (shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ)) where
  toFun i := i.commShiftIso 1
  invFun := ofOne
  left_inv _ := ext_of_one (ofOne_commShiftIso_one _)
  right_inv := ofOne_commShiftIso_one

end OfOne

end Functor.CommShift

end CategoryTheory
