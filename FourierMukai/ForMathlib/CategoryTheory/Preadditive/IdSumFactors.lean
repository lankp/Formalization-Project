/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Natural transformations given on the summands of all objects

Let `F` and `G` be additive functors out of a preadditive category `C`, and let `P` be a class of
objects such that the identity of every object of `C` is a finite sum of morphisms factoring through
objects of `P`; for instance, every object of `C` is a finite direct sum of objects of `P`. A family
of morphisms `F X ⟶ G X` for `X` in `P` that is natural for the morphisms between objects of `P`
extends to one and only one natural transformation `F ⟶ G`.

## Main definitions

* `CategoryTheory.ObjectProperty.IdSumFactors`: the identity of `X` is a finite sum of morphisms
  factoring through objects of `P`.
* `CategoryTheory.NatTrans.ofIdSumFactors`: the natural transformation extending the given family.

## Main results

* `CategoryTheory.NatTrans.ofIdSumFactors_app`: it extends the given family.
* `CategoryTheory.NatTrans.ext_of_idSumFactors`: a natural transformation is determined by its
  components at the objects of `P`.
-/

@[expose] public noncomputable section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D]

/-- The identity of `X` is a finite sum of morphisms that factor through objects of `P`. This holds
if `X` is a finite direct sum of objects of `P`. -/
def ObjectProperty.IdSumFactors (P : ObjectProperty C) (X : C) : Prop :=
  ∃ (n : ℕ) (Y : Fin n → C) (p : ∀ i, X ⟶ Y i) (j : ∀ i, Y i ⟶ X),
    (∀ i, P (Y i)) ∧ ∑ i, p i ≫ j i = 𝟙 X

namespace NatTrans

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {P : ObjectProperty C}

omit [G.Additive] in
/-- Two morphisms out of `F X` agree if they agree after every `F Y ⟶ F X` with `Y` in `P`. -/
theorem hom_ext_of_idSumFactors {X : C} (hX : P.IdSumFactors X) {Z : D} {a b : F.obj X ⟶ Z}
    (h : ∀ Y, P Y → ∀ j : Y ⟶ X, F.map j ≫ a = F.map j ≫ b) : a = b := by
  obtain ⟨n, Y, p, j, hY, hid⟩ := hX
  have key (c : F.obj X ⟶ Z) : c = ∑ i, F.map (p i) ≫ F.map (j i) ≫ c := by
    conv_lhs => rw [← Category.id_comp c, ← F.map_id, ← hid, F.map_sum, Preadditive.sum_comp]
    simp
  rw [key a, key b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h _ (hY i)]

omit [G.Additive] in
/-- A natural transformation is determined by its components at the objects of `P`, if the identity
of every object is a finite sum of morphisms factoring through objects of `P`. -/
theorem ext_of_idSumFactors (hP : ∀ X, P.IdSumFactors X) {α β : F ⟶ G}
    (h : ∀ X, P X → α.app X = β.app X) : α = β := by
  ext X
  refine hom_ext_of_idSumFactors (hP X) fun Y hY j ↦ ?_
  rw [α.naturality, β.naturality, h Y hY]

variable (a : ∀ X, P X → (F.obj X ⟶ G.obj X))
  (ha : ∀ ⦃X Y : C⦄ (hX : P X) (hY : P Y) (f : X ⟶ Y), F.map f ≫ a Y hY = a X hX ≫ G.map f)

omit [F.Additive] in
include ha in
/-- At every object there is a morphism `F X ⟶ G X` compatible with the given ones at the objects
of `P`. -/
theorem exists_map_comp_eq_of_idSumFactors {X : C} (hX : P.IdSumFactors X) :
    ∃ b : F.obj X ⟶ G.obj X,
      ∀ Y (hY : P Y) (j : Y ⟶ X), F.map j ≫ b = a Y hY ≫ G.map j := by
  obtain ⟨n, Y, p, j, hY, hid⟩ := hX
  refine ⟨∑ i, F.map (p i) ≫ a (Y i) (hY i) ≫ G.map (j i), fun Z hZ q ↦ ?_⟩
  have key (i : Fin n) : F.map q ≫ F.map (p i) ≫ a (Y i) (hY i) ≫ G.map (j i) =
      a Z hZ ≫ G.map (q ≫ p i ≫ j i) := by
    rw [← F.map_comp_assoc, reassoc_of% ha hZ (hY i) (q ≫ p i)]
    simp
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun i _ ↦ key i, ← Preadditive.comp_sum,
    ← G.map_sum, ← Preadditive.comp_sum, hid, Category.comp_id]

/-- **A family natural on `P` extends to a natural transformation**, if the identity of every object
is a finite sum of morphisms factoring through objects of `P`; its components at the objects of `P`
are the given ones (`ofIdSumFactors_app`). -/
def ofIdSumFactors (hP : ∀ X, P.IdSumFactors X) : F ⟶ G where
  app X := (exists_map_comp_eq_of_idSumFactors a ha (hP X)).choose
  naturality X Y f := by
    refine hom_ext_of_idSumFactors (hP X) fun Z hZ j ↦ ?_
    rw [← F.map_comp_assoc, (exists_map_comp_eq_of_idSumFactors a ha (hP Y)).choose_spec Z hZ,
      reassoc_of% (exists_map_comp_eq_of_idSumFactors a ha (hP X)).choose_spec Z hZ, G.map_comp]

/-- The natural transformation `F ⟶ G` that extends a family `a` natural on the objects with the
property `P` has the component `a X` at every object `X` with that property. -/
@[simp]
theorem ofIdSumFactors_app (hP : ∀ X, P.IdSumFactors X) (X : C) (hX : P X) :
    (ofIdSumFactors a ha hP).app X = a X hX := by
  have h := (exists_map_comp_eq_of_idSumFactors a ha (hP X)).choose_spec X hX (𝟙 X)
  simpa [ofIdSumFactors] using h

end NatTrans

end CategoryTheory
