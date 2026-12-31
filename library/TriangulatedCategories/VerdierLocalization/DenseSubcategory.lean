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
public import Preliminaries.Categories.ObjectProperty.RetractDense
public import Preliminaries.DerivedCategories.KGroup.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
import TriangulatedCategories.VerdierLocalization.RetractClosure

/-!
# Dense triangulated subcategories and the Grothendieck group

A dense, strictly full triangulated subcategory `P` of a triangulated category `C` is determined by
a subgroup of `K₀(C)`: an object lies in `P` if and only if its class lies in the subgroup.

The subgroup is the kernel of a homomorphism from `K₀(C)` to the group of the objects of `C` up to
the relation that `X` and `Y` have a common complement `Z`, with `X ⊞ Z` and `Y ⊞ Z` in `P`.

## Main results

* `CategoryTheory.ObjectProperty.IsRetractDense.exists_addSubgroup`: the subgroup.

## References

* [Tho97] R. W. Thomason, Theorem 2.1.

## Tags

dense subcategory, triangulated category, Grothendieck group
-/

public section

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- The interchange of the inner summands of a sum of two sums. -/
@[simps]
private noncomputable def biprodInterchange (X Y Z W : C) :
    (X ⊞ Y) ⊞ (Z ⊞ W) ≅ (X ⊞ Z) ⊞ (Y ⊞ W) where
  hom := biprod.lift (biprod.map biprod.fst biprod.fst) (biprod.map biprod.snd biprod.snd)
  inv := biprod.lift (biprod.map biprod.fst biprod.fst) (biprod.map biprod.snd biprod.snd)

end Limits

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : ObjectProperty C}
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- A triangulated subcategory contains the sums of its objects. -/
private theorem prop_biprod' {X Y : C} (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished X Y) hX hY

/-- A triangulated subcategory that contains `X` and `X ⊞ Y` contains `Y`. -/
private theorem prop_of_prop_biprod_left {X Y : C} (hX : P X) (h : P (X ⊞ Y)) : P Y :=
  P.ext_of_isTriangulatedClosed₃ _ (binaryBiproductTriangle_distinguished X Y) hX h

/-- Two objects are related if they have a common complement with respect to `P`. -/
private def complementRel (P : ObjectProperty C) (X Y : C) : Prop :=
  ∃ Z, P (X ⊞ Z) ∧ P (Y ⊞ Z)

private theorem complementRel_trans {X Y Z : C} (h : complementRel P X Y)
    (h' : complementRel P Y Z) : complementRel P X Z := by
  obtain ⟨V, hX, hY⟩ := h
  obtain ⟨W, hY', hZ⟩ := h'
  refine ⟨V ⊞ (Y ⊞ W), P.prop_of_iso (biprod.associator X V _) (prop_biprod' hX hY'),
    P.prop_of_iso ?_ (prop_biprod' hZ hY)⟩
  -- `(Z ⊞ W) ⊞ (Y ⊞ V) ≅ Z ⊞ (V ⊞ (Y ⊞ W))`
  exact biprod.associator Z W _ ≪≫ biprod.mapIso (.refl Z)
    ((biprod.associator W Y V).symm ≪≫ biprod.braiding _ _ ≪≫
      biprod.mapIso (.refl V) (biprod.braiding W Y))

private theorem complementRel_biprod {X X' Y Y' : C} (h : complementRel P X X')
    (h' : complementRel P Y Y') : complementRel P (X ⊞ Y) (X' ⊞ Y') := by
  obtain ⟨V, h₁, h₂⟩ := h
  obtain ⟨W, h₃, h₄⟩ := h'
  exact ⟨V ⊞ W, P.prop_of_iso (biprodInterchange _ _ _ _) (prop_biprod' h₁ h₃),
    P.prop_of_iso (biprodInterchange _ _ _ _) (prop_biprod' h₂ h₄)⟩

private theorem complementRel_of_iso (hP : P.IsRetractDense) {X Y : C} (e : X ≅ Y) :
    complementRel P X Y :=
  ⟨X⟦(1 : ℤ)⟧, hP.prop_biprod_shift X,
    P.prop_of_iso (biprod.mapIso e (.refl _)) (hP.prop_biprod_shift X)⟩

/-- The relation of having a common complement, for a dense subcategory. -/
private def complementSetoid (hP : P.IsRetractDense) : Setoid C where
  r := complementRel P
  iseqv := ⟨fun X ↦ complementRel_of_iso hP (.refl X), fun ⟨Z, h, h'⟩ ↦ ⟨Z, h', h⟩,
    complementRel_trans⟩

/-- The objects up to common complements. -/
private def ComplementGroup (hP : P.IsRetractDense) : Type _ :=
  _root_.Quotient (complementSetoid hP)

/-- The class of an object. -/
private def complementClass (hP : P.IsRetractDense) (X : C) : ComplementGroup hP :=
  _root_.Quotient.mk (complementSetoid hP) X

private theorem complementClass_eq_iff (hP : P.IsRetractDense) {X Y : C} :
    complementClass hP X = complementClass hP Y ↔ complementRel P X Y :=
  _root_.Quotient.eq (r := complementSetoid hP)

private noncomputable instance (hP : P.IsRetractDense) : Add (ComplementGroup hP) :=
  ⟨_root_.Quotient.map₂ (· ⊞ ·) fun _ _ h _ _ h' ↦ complementRel_biprod h h'⟩

private noncomputable instance (hP : P.IsRetractDense) : Zero (ComplementGroup hP) :=
  ⟨complementClass hP 0⟩

private noncomputable instance (hP : P.IsRetractDense) : Neg (ComplementGroup hP) :=
  ⟨fun a ↦ complementClass hP ((_root_.Quotient.out a)⟦(1 : ℤ)⟧)⟩

private noncomputable instance (hP : P.IsRetractDense) : AddCommGroup (ComplementGroup hP) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact (complementClass_eq_iff hP).2 (complementRel_of_iso hP (biprod.associator X Y Z))
  zero_add := by
    rintro ⟨X⟩
    exact (complementClass_eq_iff hP).2
      (complementRel_of_iso hP (isoZeroBiprod (isZero_zero C)).symm)
  add_zero := by
    rintro ⟨X⟩
    exact (complementClass_eq_iff hP).2
      (complementRel_of_iso hP (isoBiprodZero (isZero_zero C)).symm)
  add_comm := by
    rintro ⟨X⟩ ⟨Y⟩
    exact (complementClass_eq_iff hP).2 (complementRel_of_iso hP (biprod.braiding X Y))
  neg_add_cancel a := by
    refine (congrArg (-a + ·) (_root_.Quotient.out_eq a : complementClass hP _ = a).symm).trans
      ((complementClass_eq_iff hP).2 ⟨0, ?_, ?_⟩)
    · exact P.prop_of_iso (biprod.braiding _ _ ≪≫ isoBiprodZero (isZero_zero C))
        (hP.prop_biprod_shift (_root_.Quotient.out a))
    · exact prop_biprod' (P.prop_of_isZero (isZero_zero C)) (P.prop_of_isZero (isZero_zero C))

private theorem complementClass_biprod (hP : P.IsRetractDense) (X Y : C) :
    complementClass hP (X ⊞ Y) = complementClass hP X + complementClass hP Y := rfl

private theorem complementClass_eq_zero_iff (hP : P.IsRetractDense) {X : C} :
    complementClass hP X = 0 ↔ P X := by
  refine (complementClass_eq_iff hP).trans ⟨fun ⟨Z, h, h'⟩ ↦ ?_, fun h ↦ ⟨0, ?_, ?_⟩⟩
  · exact prop_of_prop_biprod_left
      (prop_of_prop_biprod_left (P.prop_of_isZero (isZero_zero C)) h')
      (P.prop_of_iso (biprod.braiding X Z) h)
  · exact prop_biprod' h (P.prop_of_isZero (isZero_zero C))
  · exact prop_biprod' (P.prop_of_isZero (isZero_zero C)) (P.prop_of_isZero (isZero_zero C))

/-- The objects of a distinguished triangle may be replaced by isomorphic ones. -/
private theorem exists_distTriang_of_iso {T : Triangle C} (hT : T ∈ distTriang C) {X Y Z : C}
    (e₁ : X ≅ T.obj₁) (e₂ : Y ≅ T.obj₂) (e₃ : Z ≅ T.obj₃) :
    ∃ (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang C :=
  ⟨e₁.hom ≫ T.mor₁ ≫ e₂.inv, e₂.hom ≫ T.mor₂ ≫ e₃.inv, e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦1⟧',
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁ e₂ e₃ (by simp) (by simp)
      (by simp [← Functor.map_comp]))⟩

/-- The sum of a distinguished triangle and the split triangle on `Y` and `Z`. -/
private theorem exists_distTriang_biprod {T : Triangle C} (hT : T ∈ distTriang C) (Y Z : C) :
    ∃ (a : T.obj₁ ⊞ Y ⟶ T.obj₂ ⊞ (Y ⊞ Z)) (b : T.obj₂ ⊞ (Y ⊞ Z) ⟶ T.obj₃ ⊞ Z)
      (c : T.obj₃ ⊞ Z ⟶ (T.obj₁ ⊞ Y)⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang C := by
  let T' : WalkingPair → Triangle C :=
    fun j ↦ WalkingPair.casesOn j T (binaryBiproductTriangle Y Z)
  have hP := productTriangle_distinguished T' fun j ↦ by
    cases j
    exacts [hT, binaryBiproductTriangle_distinguished Y Z]
  let e (F : WalkingPair → C) : F .left ⊞ F .right ≅ ∏ᶜ F :=
    { hom := Pi.lift fun j ↦ WalkingPair.casesOn j biprod.fst biprod.snd
      inv := biprod.lift (Pi.π F .left) (Pi.π F .right)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext j; cases j <;> simp }
  exact exists_distTriang_of_iso hP (e fun j ↦ (T' j).obj₁) (e fun j ↦ (T' j).obj₂)
    (e fun j ↦ (T' j).obj₃)

/-- The class is additive on distinguished triangles. -/
private theorem complementClass_obj₂ (hP : P.IsRetractDense) {T : Triangle C}
    (hT : T ∈ distTriang C) : complementClass hP T.obj₂ =
      complementClass hP T.obj₁ + complementClass hP T.obj₃ := by
  obtain ⟨a, b, c, h⟩ := exists_distTriang_biprod hT (T.obj₁⟦(1 : ℤ)⟧) (T.obj₃⟦(1 : ℤ)⟧)
  exact (complementClass_eq_iff hP).2 ⟨T.obj₁⟦(1 : ℤ)⟧ ⊞ T.obj₃⟦(1 : ℤ)⟧,
    P.ext_of_isTriangulatedClosed₂ _ h (hP.prop_biprod_shift _) (hP.prop_biprod_shift _),
    P.prop_of_iso (biprodInterchange _ _ _ _)
      (prop_biprod' (hP.prop_biprod_shift _) (hP.prop_biprod_shift _))⟩

/-- **Dense triangulated subcategories are determined by a subgroup of `K₀`**: for a dense, strictly
full triangulated subcategory `P` of a triangulated category `C` there is a subgroup `H` of `K₀(C)`
such that an object lies in `P` if and only if its class lies in `H`.  This is the part of
[Tho97, Theorem 2.1] that recovers `P` from
the subgroup. -/
theorem IsRetractDense.exists_addSubgroup (hP : P.IsRetractDense) :
    ∃ H : AddSubgroup (K0 C), ∀ X : C, P X ↔ K0.cls X ∈ H := by
  let φ : K0 C →+ ComplementGroup hP :=
    QuotientAddGroup.lift _ (FreeAbelianGroup.lift (complementClass hP)) fun x hx ↦ by
      refine (AddSubgroup.closure_le (K := (FreeAbelianGroup.lift (complementClass hP)).ker)).2
        ?_ hx
      rintro _ ⟨T, hT, rfl⟩
      simp [AddMonoidHom.mem_ker, complementClass_obj₂ hP hT]
  have hφ (X : C) : φ (K0.cls X) = complementClass hP X := FreeAbelianGroup.lift_apply_of _ _
  exact ⟨φ.ker, fun X ↦ by rw [AddMonoidHom.mem_ker, hφ, complementClass_eq_zero_iff]⟩

end ObjectProperty

end CategoryTheory
