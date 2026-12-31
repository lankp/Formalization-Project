/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# A coproduct as the sum of one summand and the others

Let $c$ be a coproduct of copies of an object $U$ of a preadditive category, indexed by $I$, and let
$j \in I$. Then $c$ is the sum of the `j`-th copy of $U$ and the coproduct over $I \setminus \{j\}$.

## Main definitions

* `CategoryTheory.Limits.Cofan.toSummand`, `CategoryTheory.Limits.Cofan.toComplement`,
  `CategoryTheory.Limits.Cofan.ofComplement`: the projections and the inclusion.

## Main results

* `CategoryTheory.Limits.Cofan.toSummand_add_toComplement`: the decomposition of the identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits.Cofan

variable {C : Type*} [Category* C] [Preadditive C] {U : C} {I : Type u} [DecidableEq I] (j : I)
  {c : Cofan fun _ : I ↦ U} (h : IsColimit c) {c' : Cofan fun _ : {i // i ≠ j} ↦ U}
  (h' : IsColimit c')

/-- The projection of a coproduct of copies of $U$ to the coproduct without the `j`-th summand. -/
def toComplement : c.pt ⟶ c'.pt :=
  Cofan.IsColimit.desc h fun i ↦ if hi : i = j then 0 else c'.inj ⟨i, hi⟩

/-- The projection of a coproduct of copies of $U$ to the `j`-th summand. -/
def toSummand : c.pt ⟶ U := Cofan.IsColimit.desc h fun i ↦ if i = j then 𝟙 U else 0

/-- The inclusion of the coproduct without the `j`-th summand. -/
def ofComplement : c'.pt ⟶ c.pt := Cofan.IsColimit.desc h' fun i ↦ c.inj i.1

@[reassoc]
theorem inj_toComplement_self :
    c.inj j ≫ toComplement j h (c' := c') = 0 := by
  rw [toComplement, Cofan.IsColimit.fac, dite_eq_left rfl]

@[reassoc]
theorem inj_toComplement (i : {i // i ≠ j}) :
    c.inj i.1 ≫ toComplement j h (c' := c') = c'.inj i := by
  rw [toComplement, Cofan.IsColimit.fac, dite_eq_right i.2]

@[reassoc]
theorem inj_toSummand_self :
    c.inj j ≫ toSummand j h = 𝟙 U := by
  rw [toSummand, Cofan.IsColimit.fac, ite_eq_left rfl]

@[reassoc]
theorem inj_toSummand (i : {i // i ≠ j}) :
    c.inj i.1 ≫ toSummand j h = 0 := by
  rw [toSummand, Cofan.IsColimit.fac, ite_eq_right i.2]

omit [Preadditive C] [DecidableEq I] in
@[reassoc]
theorem inj_ofComplement (i : {i // i ≠ j}) :
    c'.inj i ≫ ofComplement j h' (c := c) = c.inj i.1 := by
  rw [ofComplement, Cofan.IsColimit.fac]

/-- The coproduct is the sum of the `j`-th summand and the coproduct of the others. -/
theorem toSummand_add_toComplement :
    toSummand j h ≫ c.inj j + toComplement j h ≫ ofComplement j h' = 𝟙 c.pt := by
  refine Cofan.IsColimit.hom_ext h _ _ fun i ↦ ?_
  rw [Preadditive.comp_add, Category.comp_id]
  by_cases hi : i = j
  · subst hi
    rw [inj_toSummand_self_assoc, inj_toComplement_self_assoc, zero_comp, add_zero]
  · rw [inj_toSummand_assoc j h ⟨i, hi⟩, inj_toComplement_assoc j h ⟨i, hi⟩, inj_ofComplement,
      zero_comp, zero_add]

theorem ofComplement_toSummand : ofComplement j h' ≫ toSummand j h = 0 :=
  Cofan.IsColimit.hom_ext h' _ _ fun i ↦ by
    rw [inj_ofComplement_assoc, inj_toSummand, comp_zero]

theorem ofComplement_toComplement : ofComplement j h' ≫ toComplement j h = 𝟙 _ :=
  Cofan.IsColimit.hom_ext h' _ _ fun i ↦ by
    rw [inj_ofComplement_assoc, inj_toComplement, Category.comp_id]

end CategoryTheory.Limits.Cofan
