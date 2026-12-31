/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomUnitHomothety

/-!
# Products of sections under a monoidal functor

A section of an object $A$ of a monoidal category is a morphism $1 \to A$. A monoidal functor that
makes two objects trivial makes their tensor product trivial, and in the trivializations the product
of two sections is the product of the endomorphisms of $1$ that give them.

## Main results

* `CategoryTheory.Functor.exists_iso_obj_tensorObj`
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The tensor product of two endomorphisms of the unit is their composition. -/
private theorem leftUnitor_inv_comp_tensorHom (r s : 𝟙_ D ⟶ 𝟙_ D) :
    (λ_ (𝟙_ D)).inv ≫ (r ⊗ₘ s) = (r ≫ s) ≫ (λ_ (𝟙_ D)).inv := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc]
  have h1 : (λ_ (𝟙_ D)).inv ≫ r ▷ 𝟙_ D = r ≫ (λ_ (𝟙_ D)).inv := by
    rw [unitors_inv_equal, rightUnitor_inv_naturality]
  rw [h1, Category.assoc, Category.assoc, leftUnitor_inv_naturality]

/-- **Products of sections under a monoidal functor.** Let $F$ be a monoidal functor and
$t_A \colon 1 \to F(A)$, $t_B \colon 1 \to F(B)$ isomorphisms. Then there is an isomorphism
$t \colon 1 \to F(A \otimes B)$ such that, if sections $a$ of $A$ and $b$ of $B$ are carried to
$r t_A$ and $s t_B$, then their product is carried to $r s t$. -/
theorem exists_iso_obj_tensorObj (F : C ⥤ D) [F.Monoidal] (e : 𝟙_ D ≅ F.obj (𝟙_ C)) {A B : C}
    (tA : 𝟙_ D ≅ F.obj A) (tB : 𝟙_ D ≅ F.obj B) :
    ∃ t : 𝟙_ D ≅ F.obj (A ⊗ B), ∀ (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (r s : 𝟙_ D ⟶ 𝟙_ D),
      e.hom ≫ F.map a = r ≫ tA.hom → e.hom ≫ F.map b = s ≫ tB.hom →
      e.hom ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) = (r ≫ s) ≫ t.hom := by
  let v : 𝟙_ D ≅ 𝟙_ D := Monoidal.εIso F ≪≫ e.symm
  have hv : LaxMonoidal.ε F = v.hom ≫ e.hom := by simp [v]
  refine ⟨v ≪≫ (λ_ (𝟙_ D)).symm ≪≫ (tA ⊗ᵢ tB) ≪≫ Monoidal.μIso F A B, fun a b r s ha hb ↦ ?_⟩
  rw [← cancel_epi v.hom, ← Category.assoc v.hom e.hom, ← hv]
  have h1 : LaxMonoidal.ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) =
      (λ_ (𝟙_ D)).inv ≫ ((LaxMonoidal.ε F ≫ F.map a) ⊗ₘ (LaxMonoidal.ε F ≫ F.map b)) ≫
        LaxMonoidal.μ F A B := by
    have h2 : LaxMonoidal.ε F ≫ F.map (λ_ (𝟙_ C)).inv =
        (λ_ (𝟙_ D)).inv ≫ (LaxMonoidal.ε F ⊗ₘ LaxMonoidal.ε F) ≫ LaxMonoidal.μ F _ _ := by
      have := LaxMonoidal.left_unitality_inv F (𝟙_ C)
      rw [MonoidalCategory.tensorHom_def', ← this, Category.assoc, leftUnitor_inv_naturality_assoc]
    rw [F.map_comp, reassoc_of% h2, ← LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
  rw [h1, hv, Category.assoc, Category.assoc, ha, hb, ← Category.assoc v.hom r,
    ← Category.assoc v.hom s, ← tensorHom_comp_tensorHom, Category.assoc,
    reassoc_of% leftUnitor_inv_comp_tensorHom]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Monoidal.μIso_hom, Category.assoc]
  rw [← Category.assoc s v.hom, comp_comm_tensorUnit s v.hom, Category.assoc]

end CategoryTheory.Functor
