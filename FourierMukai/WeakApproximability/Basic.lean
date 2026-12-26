/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
import Mathlib.CategoryTheory.Limits.Presentation
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import FourierMukai.WeakApproximability.Defs

/-!
# Basic definitions for *Gluing weak approximability along recollements*

This file holds the definitions of §2.1.2 and §2.1.5 of

  P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.

The development lives in its own tree (`FourierMukai/WeakApproximability/`) so that it can be moved,
unchanged, into a repository of its own.

## Main definitions

* `FourierMukai.WeakApproximability.Coprod` (in `FourierMukai/WeakApproximability/Defs.lean`): its
  closure properties and universal property `Coprod.le`.
* `FourierMukai.WeakApproximability.IsCoproductCompact`, `IsGenerator`: the two halves of
  "compact generator".
* `FourierMukai.WeakApproximability.WeakApproximationData`: Definition 2.1.

## Renderings (documented, not weakenings)

* `Coprod P` is the inductive closure: it contains `P`, is closed under
  isomorphisms, under colimits over `Discrete J` for `J : Type w` (small coproducts, for
  `w = v`) and under extensions along distinguished triangles.  `Coprod.le`
  proves that it is contained in any class with these closure properties.
* `IsCoproductCompact H` says that `Hom(H, -)` preserves `Type v`-small
  coproducts, i.e. that `H` is compact.
* `IsGenerator G` says that the shifts of `G` separate morphisms.  LP26's formulation
  "`Hom(G[n], E) = 0` for all `n` implies `E ≅ 0`" is `IsZeroDetecting`
  (`FourierMukai/WeakApproximability/GeneratorBridge.lean`).
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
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

lemma le_coprod : P ≤ Coprod.{w} P := fun X hX => .of_mem X hX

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
  exact .of_colimitPresentation pres (fun j => hf j.as)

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

/-- The `Type`-valued counterpart: the functor `Hom(H, -)` preserves `Type v`-small
coproducts.

This is strictly stronger than `IsCompactAb`: a `Type`-valued coproduct is a disjoint union, so this
forces every morphism `H ⟶ ∐ X_j` to factor through a single summand.  Consequently it is not closed
under binary biproducts, and it is kept only for statements that are explicitly about it (e.g. the
`IsClassicalGeneratorOnCompacts` hypothesis extracted from Stacks 09SR); every statement of [LP26]
uses `IsCompactAb`. -/
class IsCoproductCompact (H : C) : Prop where
  preserves (J : Type v) :
    PreservesColimitsOfShape (Discrete J) (coyoneda.obj (.op H))

attribute [instance] IsCoproductCompact.preserves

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

/-- Condition (1) of Definition 2.1, first half: `G ∈ T^{≤A}`. -/
theorem G_mem_le : W.t.le W.A W.G := W.isWeakApproximationData.G_mem_le

/-- Condition (1) of Definition 2.1, second half: `Hom(G, T^{≤-A}) = 0`. -/
theorem hom_vanishing {Y : C} (hY : W.t.le (-W.A) Y) (f : W.G ⟶ Y) : f = 0 :=
  W.isWeakApproximationData.hom_vanishing hY f

/-- Condition (2) of Definition 2.1: every `F ∈ T^{≤0}` admits a distinguished triangle
`E → F → D → E[1]` with `E ∈ ⟨G⟩^[-A,A]` and `D ∈ T^{≤-1}`. -/
theorem exists_triangle (F : C) (hF : W.t.le 0 F) :
    ∃ (E D : C) (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ envelope.{w} W.G (-W.A) W.A E ∧ W.t.le (-1) D :=
  W.isWeakApproximationData.exists_triangle F hF

end WeakApproximationData

end FourierMukai.WeakApproximability
