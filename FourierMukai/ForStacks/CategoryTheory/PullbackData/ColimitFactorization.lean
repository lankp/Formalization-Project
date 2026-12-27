/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.PullbackData.FactorHom
public import FourierMukai.ForStacks.CategoryTheory.PullbackData.LimitSystem
import FourierMukai.ForStacks.Algebra.StagesColimitAbove

/-!
# Factorizations over the vertex of a limit system

Let `S` be a directed system over `b` with a vertex, such that the morphisms between the pullbacks
of certain objects to the vertex are the filtered colimits of the morphisms between their pullbacks
to the stages.  If the pullback of a morphism `α` to the vertex factors through the pullback of an
object of some stage, then the pullback of `α` to a later stage does so.

## Main results

* `CategoryTheory.PullbackData.LimitSystem.IsColim.exists_comp_eq_map`: factorizations through the
  pullback of an object over `b`.
* `CategoryTheory.PullbackData.LimitSystem.exists_comp_eq_map_of_isColim_above`: factorizations
  through the pullback of an object of a stage.

## Tags

limit system, filtered colimit, factorization
-/

public section

universe v u w

namespace CategoryTheory.PullbackData

variable {A : Type u} [Category.{v} A] {D : A → Type*} [∀ a, Category* (D a)] {P : PullbackData A D}

/-- The map attached to a factorization is compatible with composition. -/
theorem factorHom_comp_eq {a c d : A} {f : a ⟶ c} {g : c ⟶ d}
    {k : a ⟶ d} (h : f ≫ g = k) {X Y Z : D d} (φ : (P.pull g).obj X ⟶ (P.pull g).obj Y)
    (ψ : (P.pull g).obj Y ⟶ (P.pull g).obj Z) :
    P.factorHom h (φ ≫ ψ) = P.factorHom h φ ≫ P.factorHom h ψ := by
  simp [factorHom, Functor.conjHom]

namespace LimitSystem

variable {b : A} {J : Type w} [Preorder J] [IsDirectedOrder J] {S : LimitSystem b J}

/-- If the morphisms between the pullbacks of `X`, `Y` and `Z` to the vertex are the filtered
colimits of those between their pullbacks to the stages, then a factorization of the pullback of
`α : X ⟶ Z` to the vertex through the pullback of `Y` comes from such a factorization at a stage. -/
theorem IsColim.exists_comp_eq_map (hP : P.IsCoherent) {X Y Z : D b} (h₁ : S.IsColim P X Y)
    (h₂ : S.IsColim P Y Z) (h₃ : S.IsColim P X Z) (α : X ⟶ Z)
    {γ : (P.pull S.limitToBase).obj X ⟶ (P.pull S.limitToBase).obj Y}
    {β : (P.pull S.limitToBase).obj Y ⟶ (P.pull S.limitToBase).obj Z}
    (h : γ ≫ β = (P.pull S.limitToBase).map α) :
    ∃ (j : J) (c : (P.pull (S.toBase j)).obj X ⟶ (P.pull (S.toBase j)).obj Y)
      (b : (P.pull (S.toBase j)).obj Y ⟶ (P.pull (S.toBase j)).obj Z),
      c ≫ b = (P.pull (S.toBase j)).map α := by
  obtain ⟨i₁, c, rfl⟩ := h₁.exists_stage γ
  obtain ⟨i₂, b, rfl⟩ := h₂.exists_stage β
  obtain ⟨i, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
  obtain ⟨j, hj, h'⟩ := h₃.exists_trans_eq i
    (S.trans P X Y i₁ i hi₁ c ≫ S.trans P Y Z i₂ i hi₂ b) ((P.pull (S.toBase i)).map α) (by
      refine (factorHom_comp_eq _ _ _).trans ?_
      refine (congrArg₂ (· ≫ ·) (projHom_trans hP X Y hi₁ c) (projHom_trans hP Y Z hi₂ b)).trans ?_
      exact h.trans (PullbackData.factorHom_pull_map _ _ α).symm)
  exact ⟨j, _, _, (factorHom_comp_eq _ _ _).symm.trans
    (h'.trans (PullbackData.factorHom_pull_map _ _ α))⟩

/-- Let `C` be an object over the stage `i`, such that the morphisms between the pullbacks of `C`
and of the restrictions of `X` and `Z` to the stage `i` satisfy the colimit condition.  A
factorization of the pullback of `α : X ⟶ Z` to the vertex through the pullback of `C` comes from a
factorization at a stage `j ≥ i` through the pullback of `C`. -/
theorem exists_comp_eq_map_of_isColim_above (hP : P.IsCoherent) {i : J} {X Z : D b}
    {C : D (S.stage i)} (h₁ : (S.above i).IsColim P ((P.pull (S.toBase i)).obj X) C)
    (h₂ : (S.above i).IsColim P C ((P.pull (S.toBase i)).obj Z))
    (h₃ : (S.above i).IsColim P ((P.pull (S.toBase i)).obj X) ((P.pull (S.toBase i)).obj Z))
    (α : X ⟶ Z) {C' : D S.limit} (c : C' ≅ (P.pull (S.proj i)).obj C)
    {γ' : (P.pull S.limitToBase).obj X ⟶ C'} {β' : C' ⟶ (P.pull S.limitToBase).obj Z}
    (h : γ' ≫ β' = (P.pull S.limitToBase).map α) :
    ∃ (j : J) (hij : i ≤ j)
      (γ : (P.pull (S.toBase j)).obj X ⟶ (P.pull (S.transition hij)).obj C)
      (β : (P.pull (S.transition hij)).obj C ⟶ (P.pull (S.toBase j)).obj Z),
      γ ≫ β = (P.pull (S.toBase j)).map α := by
  have := Stacks.isDirectedOrder_above i
  let t := P.triangle (S.proj_toBase i)
  have ht : (t.inv.app X ≫ γ' ≫ c.hom) ≫ c.inv ≫ β' ≫ t.hom.app Z =
      (P.pull (S.proj i)).map ((P.pull (S.toBase i)).map α) := by
    simp only [Category.assoc, c.hom_inv_id_assoc, reassoc_of% h]
    exact (Iso.inv_comp_eq (t.app X)).2 (t.hom.naturality α)
  obtain ⟨j, γ, β, hγβ⟩ : ∃ (j : {j // i ≤ j})
      (γ : (P.pull (S.transition j.2)).obj ((P.pull (S.toBase i)).obj X) ⟶
        (P.pull (S.transition j.2)).obj C)
      (β : (P.pull (S.transition j.2)).obj C ⟶
        (P.pull (S.transition j.2)).obj ((P.pull (S.toBase i)).obj Z)),
      γ ≫ β = (P.pull (S.transition j.2)).map ((P.pull (S.toBase i)).map α) :=
    IsColim.exists_comp_eq_map (S := S.above i) hP h₁ h₂ h₃ _ ht
  let s := P.triangle (S.transition_toBase j.2)
  refine ⟨j, j.2, s.hom.app X ≫ γ, β ≫ s.inv.app Z, ?_⟩
  rw [Category.assoc, reassoc_of% hγβ, ← Category.assoc]
  exact (Iso.comp_inv_eq (s.app Z)).2 (s.hom.naturality α).symm

end LimitSystem

end CategoryTheory.PullbackData
