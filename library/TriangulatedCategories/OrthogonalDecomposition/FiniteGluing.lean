/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.OrthogonalDecomposition.Adjunction

/-!
# Gluing objects along finitely many orthogonal adjunctions

Let $L_i \colon \mathcal{C} \to \mathcal{D}_i$ be finitely many additive functors with fully
faithful right adjoints $R_i$, such that $L_i R_j = 0$ for $i \ne j$ and such that a morphism of
$\mathcal{C}$ is invertible if all its images are. The example is the restriction of sheaves to the
members of a finite cover by disjoint open subsets. Then an object of $\mathcal{C}$ is the same as a
family of objects of the $\mathcal{D}_i$, up to isomorphism.

## Main results

* `CategoryTheory.Adjunction.exists_forall_nonempty_iso`: every family of objects of the
  $\mathcal{D}_i$ comes from an object of $\mathcal{C}$.
* `CategoryTheory.Adjunction.nonempty_iso_of_forall_nonempty_iso`: two objects with isomorphic
  images are isomorphic.
-/

public section

universe w v v' u u'

namespace CategoryTheory.Adjunction

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {ι : Type w} [Finite ι] {D : ι → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} (adj : ∀ i, L i ⊣ R i) [∀ i, (L i).Additive]
  [∀ i, IsIso (adj i).counit] (hLR : ∀ i j, i ≠ j → ∀ Y, IsZero ((L i).obj ((R j).obj Y)))

include adj hLR

/-- Every family of objects $Y_i$ of $\mathcal{D}_i$ has an object $X$ with $L_i X \cong Y_i$, the
direct sum of the $R_i Y_i$. -/
theorem exists_forall_nonempty_iso (Y : ∀ i, D i) :
    ∃ X : C, ∀ i, Nonempty ((L i).obj X ≅ Y i) := by
  refine ⟨⨁ fun i ↦ (R i).obj (Y i), fun i ↦ ?_⟩
  have := (L i).isIso_map_biproduct_π (fun i ↦ (R i).obj (Y i)) i
    fun j hj ↦ hLR i j hj.symm _
  exact ⟨asIso ((L i).map (biproduct.π (fun i ↦ (R i).obj (Y i)) i)) ≪≫
    asIso ((adj i).counit.app (Y i))⟩

/-- The units give an isomorphism $X \cong \bigoplus_i R_i L_i X$. -/
theorem nonempty_iso_biproduct
    (hL : ∀ ⦃A B : C⦄ (f : A ⟶ B), (∀ i, IsIso ((L i).map f)) → IsIso f) (X : C) :
    Nonempty (X ≅ ⨁ fun i ↦ (R i).obj ((L i).obj X)) := by
  let φ : X ⟶ ⨁ fun i ↦ (R i).obj ((L i).obj X) := biproduct.lift fun i ↦ (adj i).unit.app X
  have hφ : IsIso φ := by
    refine hL _ fun i ↦ ?_
    have h₁ := (L i).isIso_map_biproduct_π (fun i ↦ (R i).obj ((L i).obj X)) i
      fun j hj ↦ hLR i j hj.symm _
    have h₂ : IsIso ((L i).map ((adj i).unit.app X)) := by
      rw [IsIso.eq_inv_of_inv_hom_id ((adj i).left_triangle_components X)]
      infer_instance
    have h₃ : IsIso ((L i).map φ ≫ (L i).map (biproduct.π _ i)) := by
      rwa [← (L i).map_comp, biproduct.lift_π]
    exact IsIso.of_isIso_comp_right _ ((L i).map (biproduct.π _ i))
  exact ⟨asIso φ⟩

/-- Two objects of $\mathcal{C}$ whose images in every $\mathcal{D}_i$ are isomorphic are
isomorphic. -/
theorem nonempty_iso_of_forall_nonempty_iso
    (hL : ∀ ⦃A B : C⦄ (f : A ⟶ B), (∀ i, IsIso ((L i).map f)) → IsIso f) {X Y : C}
    (h : ∀ i, Nonempty ((L i).obj X ≅ (L i).obj Y)) : Nonempty (X ≅ Y) :=
  ⟨(nonempty_iso_biproduct adj hLR hL X).some ≪≫
    biproduct.mapIso (fun i ↦ (R i).mapIso (h i).some) ≪≫
    (nonempty_iso_biproduct adj hLR hL Y).some.symm⟩

end CategoryTheory.Adjunction
