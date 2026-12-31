/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# The projections of a free sheaf of modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v₁ u₁

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

section Projection

attribute [local instance] Classical.propDecidable

/-- The `i`-th projection of the free sheaf of modules on `I`. -/
noncomputable def freeProjection {I : Type u} (i : I) : free (R := R) I ⟶ unit R :=
  Sigma.desc fun j ↦ if j = i then 𝟙 _ else 0

/-- The `i`-th projection on the `j`-th summand is the identity if `j = i` and zero otherwise. -/
private theorem ιFree_comp_freeProjection_classical {I : Type u} (i j : I) :
    ιFree (R := R) j ≫ freeProjection i = if j = i then 𝟙 (unit R) else 0 :=
  Sigma.ι_comp_desc _ _

/-- The `i`-th projection is the identity on the `i`-th summand. -/
@[reassoc (attr := simp)]
lemma ιFree_comp_freeProjection_self {I : Type u} (i : I) :
    ιFree (R := R) i ≫ freeProjection i = 𝟙 (unit R) :=
  (ιFree_comp_freeProjection_classical i i).trans (ite_eq_left rfl)

/-- The `i`-th projection is zero on the `j`-th summand for `j ≠ i`. -/
@[reassoc (attr := simp)]
lemma ιFree_comp_freeProjection_of_ne {I : Type u} {i j : I} (hij : j ≠ i) :
    ιFree (R := R) j ≫ freeProjection i = 0 :=
  (ιFree_comp_freeProjection_classical i j).trans (ite_eq_right hij)

end Projection

/-- For finite `I`, the sum of the projections, followed by the inclusions, is the identity. -/
lemma sum_freeProjection_comp_ιFree {I : Type u} [Fintype I] :
    ∑ i, freeProjection (R := R) i ≫ ιFree i = 𝟙 (free (R := R) I) := by
  have key : ∀ j : I, ιFree (R := R) j ≫ ∑ i, freeProjection (R := R) i ≫ ιFree i =
      ιFree (R := R) j := by
    intro j
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← Category.assoc, ιFree_comp_freeProjection_self, Category.id_comp]
    · intro b _ hb
      rw [← Category.assoc, ιFree_comp_freeProjection_of_ne (Ne.symm hb), zero_comp]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  change ιFree (R := R) j ≫ (∑ i, freeProjection (R := R) i ≫ ιFree i) =
    ιFree (R := R) j ≫ 𝟙 (free (R := R) I)
  rw [Category.comp_id]
  exact key j

/-- For finite `I`, a morphism to the free sheaf of modules on `I` is the sum of its components. -/
lemma eq_sum_comp_freeProjection_comp_ιFree {I : Type u} [Fintype I] {M : SheafOfModules.{u} R}
    (x : M ⟶ free (R := R) I) :
    x = ∑ i, (x ≫ freeProjection (R := R) i) ≫ ιFree i := by
  simp_rw [Category.assoc]
  rw [← Preadditive.comp_sum, sum_freeProjection_comp_ιFree, Category.comp_id]

end SheafOfModules
