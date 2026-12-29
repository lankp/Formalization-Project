/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Preliminaries.HomologicalAlgebra.AdditiveCategories.IdSumFactors

/-!
# Finite direct sums of objects of a given class

The finite direct sums of objects of a class `P` form the smallest class that contains `P` and the
zero objects and is closed under isomorphisms and binary direct sums. In a category in which the
endomorphism rings are finite-dimensional over a field, every object is a finite direct sum of
indecomposable objects.

## Main definitions

* `CategoryTheory.ObjectProperty.finiteSums`: the finite direct sums of objects of `P`.

## Main results

* `CategoryTheory.ObjectProperty.finiteSums_indecomposable`: the decomposition into indecomposable
  objects.
* `CategoryTheory.ObjectProperty.idSumFactors_of_finiteSums`: the identity of a finite direct sum is
  the sum of the morphisms that factor through the summands.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {P Q : ObjectProperty C}

/-- **The finite direct sums of objects of `P`**: the smallest class that contains `P` and the zero
objects and is closed under isomorphisms and binary direct sums. -/
inductive finiteSums (P : ObjectProperty C) : ObjectProperty C
  | of (X : C) (h : P X) : finiteSums P X
  | zero (X : C) (h : IsZero X) : finiteSums P X
  | biprod (X Y : C) (hX : finiteSums P X) (hY : finiteSums P Y) : finiteSums P (X ⊞ Y)
  | iso (X Y : C) (e : X ≅ Y) (hX : finiteSums P X) : finiteSums P Y

instance : P.finiteSums.IsClosedUnderIsomorphisms where
  of_iso e h := .iso _ _ e h

/-- A finite direct sum of objects that are finite direct sums of objects of `P` is a finite direct
sum of objects of `P`. -/
theorem finiteSums_trans (h : Q ≤ P.finiteSums) : Q.finiteSums ≤ P.finiteSums := by
  intro X hX
  induction hX with
  | of X hX => exact h X hX
  | zero X hX => exact .zero X hX
  | biprod X Y _ _ hX hY => exact .biprod X Y hX hY
  | iso X Y e _ hX => exact .iso X Y e hX

/-- If every object with the property `Q` has the property `P`, then every finite direct sum of
objects with the property `Q` is one of objects with the property `P`. -/
theorem finiteSums_mono (h : Q ≤ P) : Q.finiteSums ≤ P.finiteSums :=
  finiteSums_trans fun X hX ↦ .of X (h X hX)

/-- An additive functor maps the finite direct sums of objects of `P` to the finite direct sums of
the images of the objects of `P`. -/
theorem finiteSums_map {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D] (F : C ⥤ D)
    [F.Additive] {Q : ObjectProperty D} (hQ : ∀ Y, P Y → Q (F.obj Y)) {X : C}
    (hX : P.finiteSums X) : Q.finiteSums (F.obj X) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  induction hX with
  | of X hX => exact .of _ (hQ X hX)
  | zero X hX => exact .zero _ (F.map_isZero hX)
  | biprod X Y _ _ hX hY => exact .iso _ _ (F.mapBiprod X Y).symm (.biprod _ _ hX hY)
  | iso X Y e _ hX => exact .iso _ _ (F.mapIso e) hX

/-- If a full subcategory contains the objects of `P` and the zero objects and is closed under
isomorphisms and binary direct sums, a finite direct sum of objects of `P` is one in the
subcategory. -/
theorem finiteSums_fullSubcategory [Q.IsClosedUnderIsomorphisms]
    [HasBinaryBiproducts Q.FullSubcategory] (hPQ : P ≤ Q) (h0 : ∀ X, IsZero X → Q X)
    (hQ : ∀ X Y, Q X → Q Y → Q (X ⊞ Y)) {X : C} (hX : P.finiteSums X) :
    ∃ h : Q X, (P.inverseImage Q.ι).finiteSums ⟨X, h⟩ := by
  have := preservesBinaryBiproducts_of_preservesBiproducts Q.ι
  induction hX with
  | of X hX => exact ⟨hPQ X hX, .of _ hX⟩
  | zero X hX =>
    exact ⟨h0 X hX, .zero _ ((IsZero.iff_id_eq_zero _).2 (Q.ι.map_injective (hX.eq_of_src _ _)))⟩
  | biprod X Y _ _ hX hY =>
    obtain ⟨hX, hX'⟩ := hX
    obtain ⟨hY, hY'⟩ := hY
    exact ⟨hQ X Y hX hY, .iso _ _ (Q.isoMk (Q.ι.mapBiprod ⟨X, hX⟩ ⟨Y, hY⟩)) (.biprod _ _ hX' hY')⟩
  | iso X Y e _ hX =>
    obtain ⟨hX, hX'⟩ := hX
    exact ⟨Q.prop_of_iso e hX, .iso _ _ (Q.isoMk e) hX'⟩

/-! ### The identity of a finite direct sum -/

omit [HasBinaryBiproducts C] in
/-- If the identity of `X` is a sum, indexed by a finite type, of morphisms that factor through
objects with the property `P`, then `X` satisfies `P.IdSumFactors`, which asks for such a sum
indexed by some `Fin n`. -/
theorem idSumFactors_of_fintype {ι : Type*} [Fintype ι] {X : C} (Y : ι → C) (p : ∀ i, X ⟶ Y i)
    (j : ∀ i, Y i ⟶ X) (hY : ∀ i, P (Y i)) (h : ∑ i, p i ≫ j i = 𝟙 X) : P.IdSumFactors X :=
  let e := Fintype.equivFin ι
  ⟨_, Y ∘ e.symm, fun i ↦ p (e.symm i), fun i ↦ j (e.symm i), fun _ ↦ hY _,
    (e.symm.sum_comp fun i ↦ p i ≫ j i).trans h⟩

/-- If the identities of `X` and `Y` are finite sums of morphisms that factor through objects of
`P`, then so is the identity of `X ⊞ Y`. -/
theorem IdSumFactors.biprod {X Y : C} (hX : P.IdSumFactors X) (hY : P.IdSumFactors Y) :
    P.IdSumFactors (X ⊞ Y) := by
  obtain ⟨m, U, p, i, hU, h₁⟩ := hX
  obtain ⟨n, V, q, j, hV, h₂⟩ := hY
  refine idSumFactors_of_fintype (ι := Fin m ⊕ Fin n) (Sum.elim U V)
    (fun a ↦ match a with
      | .inl a => biprod.fst ≫ p a
      | .inr b => biprod.snd ≫ q b)
    (fun a ↦ match a with
      | .inl a => i a ≫ biprod.inl
      | .inr b => j b ≫ biprod.inr)
    (fun a ↦ match a with
      | .inl a => hU a
      | .inr b => hV b) ?_
  have h₁' := congr_arg
    (fun f ↦ (biprod.fst : X ⊞ Y ⟶ X) ≫ f ≫ (biprod.inl : X ⟶ X ⊞ Y)) h₁
  have h₂' := congr_arg
    (fun f ↦ (biprod.snd : X ⊞ Y ⟶ Y) ≫ f ≫ (biprod.inr : Y ⟶ X ⊞ Y)) h₂
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, Category.assoc]
    at h₁' h₂'
  rw [Fintype.sum_sum_type, ← biprod.total]
  exact congr_arg₂ (· + ·)
    ((Finset.sum_congr rfl fun a _ ↦ Category.assoc biprod.fst (p a) _).trans h₁')
    ((Finset.sum_congr rfl fun b _ ↦ Category.assoc biprod.snd (q b) _).trans h₂')

/-- **The identity of a finite direct sum of objects of `P` is a finite sum of morphisms that factor
through objects of `P`**. -/
theorem idSumFactors_of_finiteSums {X : C} (hX : P.finiteSums X) : P.IdSumFactors X := by
  induction hX with
  | of X hX => exact ⟨1, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ 𝟙 X, fun _ ↦ hX, by simp⟩
  | zero X hX => exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      hX.eq_of_src _ _⟩
  | biprod X Y _ _ hX hY => exact hX.biprod hY
  | iso X Y e _ hX =>
    obtain ⟨n, U, p, i, hU, h⟩ := hX
    exact ⟨n, U, fun a ↦ e.inv ≫ p a, fun a ↦ i a ≫ e.hom, hU, by
      have := congr_arg (fun f ↦ e.inv ≫ f ≫ e.hom) h
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using this⟩

/-! ### Indecomposable objects -/

section Indecomposable

variable (k : Type*) [Field k] [Linear k C]

/-- The endomorphisms of a direct sum given by endomorphisms of the summands. -/
private noncomputable def endBiprod (Y Z : C) : ((Y ⟶ Y) × (Z ⟶ Z)) →ₗ[k] (Y ⊞ Z ⟶ Y ⊞ Z) where
  toFun a := biprod.map a.1 a.2
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

private theorem finrank_end_add_finrank_end_le (Y Z : C) [FiniteDimensional k (Y ⊞ Z ⟶ Y ⊞ Z)]
    [FiniteDimensional k (Y ⟶ Y)] [FiniteDimensional k (Z ⟶ Z)] :
    Module.finrank k (Y ⟶ Y) + Module.finrank k (Z ⟶ Z) ≤ Module.finrank k (Y ⊞ Z ⟶ Y ⊞ Z) := by
  rw [← Module.finrank_prod]
  refine LinearMap.finrank_le_finrank_of_injective (f := endBiprod k Y Z) fun a b h ↦ ?_
  have h' : biprod.map a.1 a.2 = biprod.map b.1 b.2 := h
  have h₁ := congr_arg (fun f ↦ biprod.inl ≫ f ≫ biprod.fst) h'
  have h₂ := congr_arg (fun f ↦ biprod.inr ≫ f ≫ biprod.snd) h'
  exact Prod.ext (by simpa using h₁) (by simpa using h₂)

/-- **Every object of `P` is a finite direct sum of indecomposable objects of `P`**, if `P` is
closed under direct summands and the endomorphism rings of its objects are finite-dimensional. -/
theorem finiteSums_indecomposable [P.IsStableUnderRetracts]
    (hP : ∀ X, P X → FiniteDimensional k (X ⟶ X)) {X : C} (hX : P X) :
    finiteSums (fun Y ↦ P Y ∧ Indecomposable Y) X := by
  induction hn : Module.finrank k (X ⟶ X) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h0 : IsZero X
    · exact .zero X h0
    by_cases h : Indecomposable X
    · exact .of X ⟨hX, h⟩
    simp only [Indecomposable, h0, not_false_eq_true, true_and, not_forall, not_or] at h
    obtain ⟨Y, Z, e, hY, hZ⟩ := h
    have hPY : P Y := P.prop_of_retract ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩ hX
    have hPZ : P Z := P.prop_of_retract ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩ hX
    have := hP Y hPY
    have := hP Z hPZ
    have hpos {W : C} (hW : ¬ IsZero W) (hPW : P W) : 0 < Module.finrank k (W ⟶ W) := by
      have := hP W hPW
      have : Nontrivial (W ⟶ W) := ⟨𝟙 W, 0, fun h ↦ hW ((IsZero.iff_id_eq_zero W).2 h)⟩
      exact Module.finrank_pos
    have := hP X hX
    let E : (X ⟶ X) ≃ₗ[k] (Y ⊞ Z ⟶ Y ⊞ Z) := Linear.homCongr k e e
    have := E.finiteDimensional
    have hle := finrank_end_add_finrank_end_le k Y Z
    rw [← E.finrank_eq, hn] at hle
    have hY' := hpos hY hPY
    have hZ' := hpos hZ hPZ
    exact .iso _ _ e.symm (.biprod _ _ (ih _ (by lia) hPY rfl) (ih _ (by lia) hPZ rfl))

/-- The image of a simple object under a fully faithful additive functor is indecomposable. -/
theorem _root_.CategoryTheory.Functor.indecomposable_obj_of_simple {A : Type*} [Category* A]
    [Abelian A] (F : A ⥤ C) [F.Additive] [F.Full] [F.Faithful] (N : A) [Simple N] :
    Indecomposable (F.obj N) := by
  refine ⟨fun h ↦ Simple.not_isZero N ((IsZero.iff_id_eq_zero N).2 (F.map_injective (by
    rw [F.map_id, F.map_zero]; exact h.eq_of_src _ _))), fun Y Z e ↦ ?_⟩
  obtain ⟨a, ha⟩ := F.map_surjective (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv)
  have haa : a ≫ a = a := F.map_injective (by simp [ha])
  by_cases h0 : a = 0
  · refine .inl ((IsZero.iff_id_eq_zero Y).2 ?_)
    have h := congr_arg (fun f ↦ biprod.inl ≫ e.inv ≫ f ≫ e.hom ≫ biprod.fst) ha
    simpa [h0] using h.symm
  · have := Preadditive.mono_of_kernel_zero (kernel_zero_of_nonzero_from_simple h0)
    have := isIso_of_mono_of_nonzero h0
    have ha₁ : a = 𝟙 N := by rw [← cancel_epi a, haa, Category.comp_id]
    refine .inr ((IsZero.iff_id_eq_zero Z).2 ?_)
    have h := congr_arg (fun f ↦ biprod.inr ≫ e.inv ≫ f ≫ e.hom ≫ biprod.snd) ha
    simpa [ha₁] using h

end Indecomposable

end CategoryTheory.ObjectProperty
