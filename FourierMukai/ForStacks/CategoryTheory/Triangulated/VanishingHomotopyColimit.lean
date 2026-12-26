/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.CoproductsRetracts
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import StacksFrontier.CategoryTheory.Triangulated.CoproductComparison
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyColimit

/-!
# Sequences with zero homotopy colimit

Let `X₀ ⟶ X₁ ⟶ ⋯` be a sequence in a triangulated category with zero homotopy colimit, and `P` a
triangulated subcategory closed under countable coproducts that contains the cones of the maps of
the sequence.  Then `P` contains `X₀`.

## Main results

* `CategoryTheory.Pretriangulated.prop_of_isHomotopyColimit_of_isZero`

## References

* [Stacks Project, Tag 090Z](https://stacks.math.columbia.edu/tag/090Z)

## Tags

triangulated category, homotopy colimit, localizing subcategory
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasColimitsOfShape (Discrete ℕ) D] (P : ObjectProperty D) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]

omit [IsTriangulated D] [HasColimitsOfShape (Discrete ℕ) D] [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)] in
/-- A coproduct of morphisms with cones in `P` has its cone in `P`, if `P` is closed under
coproducts of that shape. -/
theorem trW_sigmaMap {J : Type*} [HasColimitsOfShape (Discrete J) D]
    [P.IsClosedUnderColimitsOfShape (Discrete J)] {X Y : J → D} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, P.trW (f j)) :
    P.trW (Limits.Sigma.map f) := by
  choose Z g h hT hZ using fun n ↦ (P.trW_iff (f n)).1 (hf n)
  exact (P.trW_iff _).2 ⟨_, _, _,
    coproductTriangle_distinguished (fun n ↦ Triangle.mk (f n) (g n) (h n)) hT,
    P.prop_colimit (Discrete.functor Z) fun n ↦ hZ n.as⟩

omit [HasColimitsOfShape (Discrete ℕ) D] [P.IsClosedUnderIsomorphisms]
  [P.IsClosedUnderColimitsOfShape (Discrete ℕ)] in
/-- The composite `X₀ ⟶ Xₙ` in a sequence of morphisms with cones in `P` has its cone in `P`. -/
theorem trW_map_zero (F : ℕ ⥤ D) (hF : ∀ n, P.trW (F.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    P.trW (F.map (homOfLE (Nat.zero_le n))) := by
  induction n with
  | zero =>
    rw [show homOfLE (Nat.zero_le 0) = 𝟙 _ from Subsingleton.elim _ _, F.map_id]
    exact P.trW.id_mem _
  | succ n ih =>
    rw [show homOfLE (Nat.zero_le (n + 1)) =
      homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) from Subsingleton.elim _ _, F.map_comp]
    exact P.trW.comp_mem _ _ ih (hF n)

/-- **Sequences with zero homotopy colimit**: if the maps of the sequence `X₀ ⟶ X₁ ⟶ ⋯` have their
cones in `P` and its homotopy colimit is zero, then `X₀` is in `P`. -/
theorem prop_of_isHomotopyColimit_of_isZero (F : ℕ ⥤ D)
    (hF : ∀ n, P.trW (F.map (homOfLE (Nat.le_succ n)))) {K : D} (hK : IsHomotopyColimit F K)
    (h0 : IsZero K) : P (F.obj 0) := by
  have := P.isStableUnderRetracts_of_isClosedUnderCoproducts_nat
  obtain ⟨p, q, hT⟩ := hK
  let X : ℕ → D := fun _ ↦ F.obj 0
  let s : ∐ X ⟶ ∐ X := Sigma.desc fun n ↦ Sigma.ι X n - Sigma.ι X (n + 1)
  obtain ⟨C, p', q', hT'⟩ := distinguished_cocone_triangle s
  let c : ∐ X ⟶ ∐ F.obj := Limits.Sigma.map fun n ↦ F.map (homOfLE (Nat.zero_le n))
  have hc : P.trW c := trW_sigmaMap P _ (trW_map_zero P F hF)
  obtain ⟨γ, hγ, -, -⟩ := MorphismProperty.compatible_with_triangulation _ _ hT' hT c c hc hc (by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    simp only [Triangle.mk_mor₁, s, c, Sigma.ι_comp_desc_assoc, Preadditive.sub_comp, Sigma.ι_map,
      Sigma.ι_map_assoc, Sigma.ι_comp_desc, Preadditive.comp_sub, ← F.map_comp_assoc]
    rw [Subsingleton.elim (homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n))
      (homOfLE (Nat.zero_le (n + 1)))])
  have hC : P C := by
    obtain ⟨Z, g, h, hZT, hZ⟩ := (P.trW_iff γ).1 hγ
    exact P.ext_of_isTriangulatedClosed₁ _ hZT (P.prop_of_isZero h0) hZ
  let d : ∐ X ⟶ F.obj 0 := Sigma.desc fun _ ↦ 𝟙 _
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT' d (Sigma.hom_ext _ _ fun n ↦ by
    simp [s, d, X])
  exact P.prop_of_retract ⟨Sigma.ι X 0 ≫ p', r, by
    rw [Category.assoc]
    exact (congrArg (Sigma.ι X 0 ≫ ·) hr.symm).trans (Sigma.ι_comp_desc _ _)⟩ hC

end CategoryTheory.Pretriangulated
