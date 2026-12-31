/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Unramified.Basic
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Immersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.ClosedImmersionDescent
public import SchemeTheory.LimitsOfSchemes.SmallDominantIndex

/-!
# Tails of inverse systems

An inverse system over a directed preorder and its restriction to the indices above `i₀` have the
same limit, and the restriction maps to its stage `i₀`.

## Main definitions

* `AlgebraicGeometry.limitTailForget`: the inclusion of the tail above `i₀`.
* `AlgebraicGeometry.limitTailToStage`: the transition morphisms from the tail to the stage `i₀`.

## Main results

* `AlgebraicGeometry.limitTailForget_initial`: the inclusion of the tail is initial.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {I : Type u} [Preorder I] (i₀ : I)

/-- The tail above `i₀` contains `i₀`. -/
instance nonempty_limitTail : Nonempty (LimitTail I i₀) := ⟨⟨i₀, le_rfl⟩⟩

/-- A tail of a directed preorder is directed. -/
instance isDirected_limitTail [IsDirected I (· ≤ ·)] : IsDirected (LimitTail I i₀) (· ≤ ·) where
  directed x y :=
    have ⟨k, hxk, hyk⟩ := exists_ge_ge x.1 y.1
    ⟨⟨k, x.2.trans hxk⟩, hxk, hyk⟩

/-- The inclusion of the tail of a preorder above `i₀`, as a functor between the opposite
categories. -/
abbrev limitTailForget : (LimitTail I i₀)ᵒᵖ ⥤ Iᵒᵖ :=
  (limitTailOverEquiv i₀).functor ⋙ Over.forget (op i₀)

/-- The inclusion of a tail of a directed preorder is initial. -/
instance limitTailForget_initial [IsDirected I (· ≤ ·)] : (limitTailForget i₀).Initial :=
  have : Nonempty I := ⟨i₀⟩
  inferInstanceAs ((limitTailOverEquiv i₀).functor ⋙ Over.forget (op i₀)).Initial

variable {C : Type*} [Category* C] (D : Iᵒᵖ ⥤ C)

/-- The transition morphisms of an inverse system from the stages above `k` to the stage `i₀`, for
`k ≥ i₀`. -/
def limitTailToStage {i₀ k : I} (hk : i₀ ≤ k) :
    limitTailForget k ⋙ D ⟶ (Functor.const (LimitTail I k)ᵒᵖ).obj (D.obj (op i₀)) where
  app j := D.map (homOfLE (hk.trans j.unop.2)).op
  naturality _ _ _ := (D.map_comp _ _).symm.trans (Category.comp_id _).symm

/-- The component of `limitTailToStage` at `j` is the transition morphism. -/
@[simp]
theorem limitTailToStage_app {i₀ k : I} (hk : i₀ ≤ k) (j : (LimitTail I k)ᵒᵖ) :
    (limitTailToStage D hk).app j = D.map (homOfLE (hk.trans j.unop.2)).op := rfl

/-- The projections of a cone to the stages of the tail lie over its projection to the stage
`i₀`. -/
theorem whisker_limitTailForget_π_comp (c : Cone D) :
    (c.whisker (limitTailForget i₀)).π ≫ limitTailToStage D (le_refl i₀) =
      (Functor.const _).map (c.π.app (op i₀)) :=
  NatTrans.ext (funext fun j ↦ c.w (homOfLE j.unop.2).op)

end AlgebraicGeometry

end
