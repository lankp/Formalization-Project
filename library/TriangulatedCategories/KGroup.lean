/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DerivedCategories.KGroup.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Preliminaries.DerivedCategories.KGroup.Ring

/-!
# Classes in the zeroth `K`-group of a triangulated category

Computations in AxiomMath's group `K₀(C)` of a triangulated category `C` (Stacks, Tag 0FCN).

## Main results

* `CategoryTheory.Pretriangulated.K0.cls_biproduct_const`: the class of `X^n` is `n [X]`.
* `CategoryTheory.Pretriangulated.K0.cls_eq_nsmul_of_iso_biproduct`: the same for objects of a
  triangulated subcategory.
* `CategoryTheory.Pretriangulated.K0.cls_sub_cls_mem_of_trW`: two objects joined by a morphism with
  cone in a triangulated subcategory have the same class modulo the classes of that subcategory.

## References

* [Stacks] The Stacks Project, Tags 0FCN, 0FCT

## Tags

Grothendieck group, triangulated category
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.K0

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The sum of `n + 1` copies of `X` is the sum of `X` and `n` copies of `X`. -/
private noncomputable def biproductConstSuccIso (X : C) (n : ℕ) :
    (⨁ fun _ : Fin (n + 1) ↦ X) ≅ X ⊞ ⨁ fun _ : Fin n ↦ X where
  hom := biprod.lift (biproduct.π _ 0) (biproduct.lift fun i ↦ biproduct.π _ i.succ)
  inv := biprod.desc (biproduct.ι (fun _ : Fin (n + 1) ↦ X) 0)
    (biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (n + 1) ↦ X) i.succ)
  hom_inv_id := by
    rw [biprod.lift_desc, biproduct.lift_desc, ← Fin.sum_univ_succ
      (fun i ↦ biproduct.π (fun _ : Fin (n + 1) ↦ X) i ≫ biproduct.ι (fun _ : Fin (n + 1) ↦ X) i)]
    exact biproduct.total
  inv_hom_id := by
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ (by simp) ?_)
      (biprod.hom_ext _ _ ?_ ?_)
    · refine biproduct.hom_ext _ _ fun i ↦ ?_
      simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero i).symm]
    · refine biproduct.hom_ext' _ _ fun i ↦ ?_
      simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero i)]
    · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
      obtain rfl | hij := eq_or_ne i j
      · simp
      · simp [biproduct.ι_π_ne _ hij, biproduct.ι_π_ne _ ((Fin.succ_injective n).ne hij)]

/-- The class in `K₀(C)` of the sum of `n` copies of an object `X` is `n [X]`. -/
theorem cls_biproduct_const (X : C) (n : ℕ) : cls (⨁ fun _ : Fin n ↦ X) = n • cls X := by
  induction n with
  | zero =>
    have h : IsZero (⨁ fun _ : Fin 0 ↦ X) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ i.elim0)
    rw [cls_eq_of_iso (h.iso (isZero_zero C)), cls_zero, zero_smul]
  | succ n ih =>
    have h := cls_eq_add_of_distinguished
      (binaryBiproductTriangle_distinguished X (⨁ fun _ : Fin n ↦ X))
    rw [cls_eq_of_iso (biproductConstSuccIso X n), succ_nsmul', ← ih]
    exact h

/-- Let `P` be a triangulated subcategory of `C`.  If the object `Y` of `P` is isomorphic to the sum
of `n` copies of the object `X` of `P`, then `[Y] = n [X]` in `K₀(P)`. -/
theorem cls_eq_nsmul_of_iso_biproduct (P : ObjectProperty C) [P.IsTriangulated]
    {X Y : P.FullSubcategory} {n : ℕ} (e : Y.obj ≅ ⨁ fun _ : Fin n ↦ X.obj) :
    cls Y = n • cls X := by
  rw [← cls_biproduct_const]
  exact cls_eq_of_iso (P.isoMk (e ≪≫ (P.ι.mapBiproduct fun _ : Fin n ↦ X).symm))

/-- Let `P` be a triangulated subcategory of `C` and `Q` one of `P` whose objects have their classes
in a subgroup `H` of `K₀(P)`.  If `φ : X ⟶ Y` is a morphism of objects of `P` whose cone lies in
`Q`, then `[Y] - [X]` lies in `H`. -/
theorem cls_sub_cls_mem_of_trW (P : ObjectProperty C) [P.IsTriangulated]
    {Q : ObjectProperty P.FullSubcategory} {H : AddSubgroup (K0 P.FullSubcategory)}
    (hQ : ∀ X, Q X → cls X ∈ H) {X Y : P.FullSubcategory} {φ : X.obj ⟶ Y.obj}
    (h : (Q.map P.ι).trW φ) : cls Y - cls X ∈ H := by
  obtain ⟨Z, g, δ, hT, hZ⟩ := (Q.map P.ι).trW_iff φ |>.1 h
  obtain ⟨Z', hZ', ⟨e⟩⟩ := (Q.prop_map_iff P.ι Z).1 hZ
  have hT' : Triangle.mk φ (g ≫ e.inv) (e.hom ≫ δ) ∈ distTriang C :=
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e)
  rw [show cls Y = cls X + cls Z' from
    cls_eq_add_of_distinguished_of_prop P X.property Y.property Z'.property _ _ _ hT',
    add_sub_cancel_left]
  exact hQ _ hZ'

end CategoryTheory.Pretriangulated.K0
