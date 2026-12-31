/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import TriangulatedCategories.WeakApproximability.Defs

/-!
# Basic properties of `Coprod` and of weak approximation data

Basic properties of three definitions of
`library/TriangulatedCategories/WeakApproximability/Defs.lean` ([LP26, §2.1.2, §2.1.5]): the class
`H[a,b]` of the shifts `H⟦-k⟧` with `a ≤ k ≤ b`, the closure `Coprod P` of a class under coproducts
and extensions, and weak approximation data `(G, T^{≤0}, A)`.

## Main definitions

* `DCAG.WeakApproximability.IsGenerator`: the shifts of an object separate morphisms.

## Main results

* `DCAG.WeakApproximability.Coprod.le`: the universal property of `Coprod P`.

## Implementation notes

* `Coprod P` is the inductive closure: it contains `P`, is closed under
  isomorphisms, under colimits over `Discrete J` for `J : Type w` (small coproducts, for
  `w = v`) and under extensions along distinguished triangles.  `Coprod.le`
  proves that it is contained in any class with these closure properties.
* Compactness is `IsCompactAb`
  (`library/TriangulatedCategories/WeakApproximability/Defs.lean`), for the
  functor `Hom(H, -)` to abelian groups.  With the functor to types instead, no object of a
  category with a zero object would be compact
  (`DCAG.CategoricalPreliminaries.not_isCompact_of_hasZeroObject`).
* `IsGenerator G` says that the shifts of `G` separate morphisms.  The weaker condition
  "`Hom(G[n], E) = 0` for all `n` implies `E ≅ 0`", used for weak approximability, is
  `IsZeroDetecting`
  (`library/TriangulatedCategories/WeakApproximability/Defs.lean`).

## References

* [LP26, §2.1.2, §2.1.5, Definition 2.1]
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
/-- An object lies in `H[a,b]` if and only if it is isomorphic to `H⟦-k⟧` for some integer `k` with
`a ≤ k ≤ b`. -/
lemma mem_shiftInterval {H X : C} {a b : ℤ} :
    shiftInterval H a b X ↔ ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ Nonempty (X ≅ H⟦-k⟧) :=
  Iff.rfl

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Preadditive C] in
/-- `H` itself lies in `H[a,b]` as soon as `0 ∈ [a,b]`. -/
lemma shiftInterval_self (H : C) {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    shiftInterval H a b H := by
  refine ⟨0, ha, hb, ?_⟩
  rw [neg_zero]
  exact ⟨(shiftFunctorZero C ℤ).symm.app H⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
/-- Monotonicity of `H[a,b]` in the interval. -/
lemma shiftInterval_mono (H : C) {a a' b b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    shiftInterval H a b ≤ shiftInterval H a' b' := by
  rintro X ⟨k, h₁, h₂, h₃⟩
  exact ⟨k, ha.trans h₁, h₂.trans hb, h₃⟩

namespace Coprod

variable {P : ObjectProperty C}

instance : (Coprod.{w} P).IsClosedUnderIsomorphisms where
  of_iso e hX := .of_isoClosure e hX

instance (J : Type w) : (Coprod.{w} P).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨hX⟩
    exact .of_colimitPresentation (J := J) hX.toColimitPresentation hX.prop_diag_obj

instance : (Coprod.{w} P).IsTriangulatedClosed₂ where
  ext₂' T hT h₁ h₃ := (Coprod.{w} P).le_isoClosure _ (.of_extension T hT h₁ h₃)

/-- A class `P` of objects is contained in its closure `Coprod P` under small coproducts and
extensions. -/
lemma le_coprod : P ≤ Coprod.{w} P := fun X hX ↦ .of_mem X hX

/-- Monotonicity of the coproduct/extension closure. -/
lemma monotone {P Q : ObjectProperty C} (h : P ≤ Q) : Coprod.{w} P ≤ Coprod.{w} Q := by
  intro X hX
  induction hX with
  | of_mem X hX => exact .of_mem X (h X hX)
  | of_isoClosure e _ ih => exact .of_isoClosure e ih
  | of_colimitPresentation pres _ ih => exact .of_colimitPresentation pres ih
  | of_extension T hT _ _ ih₁ ih₃ => exact .of_extension T hT ih₁ ih₃

/-- Universal property of the coproduct/extension closure. -/
lemma le {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ (J : Type w), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsTriangulatedClosed₂] (h : P ≤ Q) : Coprod.{w} P ≤ Q := by
  intro X hX
  induction hX with
  | of_mem X hX => exact h X hX
  | of_isoClosure e hX ih => exact Q.prop_of_iso e ih
  | of_colimitPresentation pres hmem ih => exact Q.prop_of_isColimit pres.isColimit ih
  | of_extension T hT h₁ h₃ ih₁ ih₃ => exact Q.ext_of_isTriangulatedClosed₂ T hT ih₁ ih₃

/-- A chosen `Type w`-indexed coproduct of members of `Coprod P` is again in it. -/
lemma of_sigma {ι : Type w} (f : ι → C) [HasCoproduct f]
    (hf : ∀ i, Coprod.{w} P (f i)) : Coprod.{w} P (∐ f) := by
  let pres : ColimitPresentation (Discrete ι) (∐ f) := .colimit (Discrete.functor f)
  exact .of_colimitPresentation pres (fun j ↦ hf j.as)

/-- A zero object lies in `Coprod P`: it is an empty coproduct. -/
lemma of_isZero {X : C} (hX : IsZero X) : Coprod.{w} P X :=
  .of_colimitPresentation (J := PEmpty)
    { diag := Discrete.functor PEmpty.elim
      ι := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim }
      isColimit :=
        { desc := fun c ↦ hX.to_ c.pt
          fac := fun _ j ↦ j.as.elim
          uniq := fun _ _ _ ↦ hX.eq_of_src _ _ } }
    fun j ↦ j.as.elim

end Coprod

/-- Generation: the shifts of `G` separate morphisms. -/
def IsGenerator (G : C) : Prop :=
  ((ObjectProperty.singleton G).shiftClosure ℤ).IsSeparating

namespace WeakApproximationData

/-! ### The conditions of weak approximation data, as projections -/

variable (W : WeakApproximationData.{w} C)

/-- The bound `A` of weak approximation data is positive. -/
theorem A_pos : 0 < W.A := W.isWeakApproximationData.A_pos

/-- The generator of weak approximation data is compact. -/
theorem G_compact : IsCompactAb.{w} W.G := W.isWeakApproximationData.G_compact

/-- The shifts of the generator of weak approximation data detect zero objects. -/
theorem G_isZeroDetecting : IsZeroDetecting W.G := W.isWeakApproximationData.G_isZeroDetecting

/-- The generator of weak approximation data `(G, T^{≤0}, A)` lies in `T^{≤A}`. -/
theorem G_mem_le : W.t.le W.A W.G := W.isWeakApproximationData.G_mem_le

/-- For weak approximation data `(G, T^{≤0}, A)`, `Hom(G, T^{≤-A}) = 0`. -/
theorem hom_vanishing {Y : C} (hY : W.t.le (-W.A) Y) (f : W.G ⟶ Y) : f = 0 :=
  W.isWeakApproximationData.hom_vanishing hY f

/-- **The approximation triangles** of weak approximation data `(G, T^{≤0}, A)`: every `F ∈ T^{≤0}`
admits a distinguished triangle `E → F → D → E[1]` with `E ∈ ⟨G⟩^[-A,A]` and `D ∈ T^{≤-1}`. -/
theorem exists_triangle (F : C) (hF : W.t.le 0 F) :
    ∃ (E D : C) (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ envelope.{w} W.G (-W.A) W.A E ∧ W.t.le (-1) D :=
  W.isWeakApproximationData.exists_triangle F hF

end WeakApproximationData

end DCAG.WeakApproximability
