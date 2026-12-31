/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/AffineLimitGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Global sections of a limit of affine schemes over a directed poset

Let `α` be a nonempty directed preorder and let `E : αᵒᵖ ⥤ Scheme` be an inverse system of affine
schemes with limit cone `c`. Global sections turn `c` into a filtered colimit of rings: every global
section of `c.pt` is the image of a global section at some stage, and a global section at a stage
which dies in the limit already dies at a later stage.

## Main results

* `AlgebraicGeometry.exists_appTop_eq_of_isAffine_of_isLimit_of_directed`: every global section of
  the limit comes from a stage.
* `AlgebraicGeometry.exists_ge_appTop_map_eq_zero_of_isAffine_of_isLimit_of_directed`: a stage
  section with vanishing image in the limit vanishes at a later stage.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {α : Type u} [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α]
  (E : αᵒᵖ ⥤ Scheme.{u}) (c : Cone E) (hc : IsLimit c) [∀ a, IsAffine (E.obj a)]

include hc

/-- For an inverse system of affine schemes over the opposite of a nonempty directed preorder, a
global section of the limit comes from a stage. -/
theorem exists_appTop_eq_of_isAffine_of_isLimit_of_directed (r : Γ(c.pt, ⊤)) :
    ∃ (a : α) (x : Γ(E.obj (op a), ⊤)), (c.π.app (op a)).appTop.hom x = r := by
  have : IsCofiltered αᵒᵖ := inferInstance
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit E c hc r
  exact ⟨j.unop, t, ht⟩

/-- A global section of a stage that vanishes in a limit of affine schemes vanishes at a later
stage. -/
theorem exists_ge_appTop_map_eq_zero_of_isAffine_of_isLimit_of_directed (a : α)
    (x : Γ(E.obj (op a), ⊤)) (hx : (c.π.app (op a)).appTop.hom x = 0) :
    ∃ (b : α) (h : a ≤ b), (E.map (homOfLE h).op).appTop.hom x = 0 := by
  have : IsCofiltered αᵒᵖ := inferInstance
  obtain ⟨j, g, hg⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit E c hc (op a) x hx
  refine ⟨j.unop, leOfHom g.unop, ?_⟩
  rwa [show (homOfLE (leOfHom g.unop)).op = g from Subsingleton.elim _ _]

end AlgebraicGeometry
