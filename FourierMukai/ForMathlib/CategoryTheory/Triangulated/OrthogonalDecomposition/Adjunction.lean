/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Basic

/-!
# Orthogonal decompositions from adjunctions

Let $R_i \colon \mathcal{D}_i \to \mathcal{T}$ be finitely many fully faithful triangulated functors
with left adjoints $L_i$, such that $L_i R_j = 0$ for $i \ne j$ and such that an object $X$ with
$L_i X = 0$ for all $i$ is zero.  Then the essential images of the $R_i$ form an orthogonal
decomposition of $\mathcal{T}$: the units of the adjunctions give an isomorphism
$X \cong \bigoplus_i R_i L_i X$.

## Main results

* `CategoryTheory.ObjectProperty.isOrthogonalDecomposition_essImage`: the orthogonal decomposition.

## Tags

triangulated category, orthogonal decomposition, adjunction
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type w} [Finite ι]

/-- An additive functor that kills all the summands other than the `i`-th one inverts the projection
of a finite direct sum to the `i`-th summand. -/
theorem Functor.isIso_map_biproduct_π {D : Type u'} [Category.{v'} D] [Preadditive D]
    (L : C ⥤ D) [L.Additive] (Y : ι → C) [HasBiproduct Y] (i : ι)
    (h : ∀ j ≠ i, IsZero (L.obj (Y j))) : IsIso (L.map (biproduct.π Y i)) := by
  cases nonempty_fintype ι
  have h₁ : ∑ j, L.map (biproduct.π Y j) ≫ L.map (biproduct.ι Y j) = 𝟙 _ := by
    simp_rw [← L.map_comp, ← L.map_sum, biproduct.total, L.map_id]
  refine ⟨L.map (biproduct.ι Y i), ?_, ?_⟩
  · refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ ?_).symm.trans h₁
    rw [(h j hj).eq_of_tgt (L.map (biproduct.π Y j)) 0, zero_comp]
  · rw [← L.map_comp, biproduct.ι_π_self, L.map_id]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {D : ι → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, HasZeroObject (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C}

/-- **The orthogonal decomposition given by adjunctions.**  Let $R_i$ be finitely many fully
faithful triangulated functors to $\mathcal{T}$ with left adjoints $L_i$, such that $L_i R_j = 0$
for $i \ne j$ and such that the $L_i$ detect zero objects together.  Then the essential images of
the $R_i$ form an orthogonal decomposition of $\mathcal{T}$. -/
theorem ObjectProperty.isOrthogonalDecomposition_essImage (adj : ∀ i, L i ⊣ R i)
    [∀ i, (R i).CommShift ℤ] [∀ i, (R i).IsTriangulated] [∀ i, (R i).Full] [∀ i, (R i).Faithful]
    (hLR : ∀ i j, i ≠ j → ∀ Y, IsZero ((L i).obj ((R j).obj Y)))
    (h0 : ∀ X, (∀ i, IsZero ((L i).obj X)) → IsZero X) :
    IsOrthogonalDecomposition fun i ↦ (R i).essImage where
  isClosedUnderIsomorphisms _ := inferInstance
  isTriangulated _ := inferInstance
  le_leftOrthogonal := by
    rintro i j hij _ ⟨A, ⟨e⟩⟩ _ f ⟨A', ⟨e'⟩⟩
    have h : e.hom ≫ f ≫ e'.inv = 0 :=
      ((adj j).homEquiv _ _).symm.injective ((hLR j i hij.symm A).eq_of_src _ _)
    rw [← cancel_epi e.hom, ← cancel_mono e'.inv, Category.assoc, h, comp_zero, zero_comp]
  exists_iso_biproduct X := by
    let φ : X ⟶ ⨁ fun i ↦ (R i).obj ((L i).obj X) := biproduct.lift fun i ↦ (adj i).unit.app X
    have hφ : IsIso φ := by
      obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle φ
      refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h0 Z fun i ↦ ?_)
      let := (adj i).leftAdjointCommShift ℤ
      have := (adj i).commShift_of_rightAdjoint ℤ
      have := (adj i).isTriangulated_leftAdjoint
      refine (Triangle.isZero₃_iff_isIso₁ _ ((L i).map_distinguished _ hT)).2 ?_
      have h₁ : IsIso ((L i).map (biproduct.π (fun i ↦ (R i).obj ((L i).obj X)) i)) :=
        (L i).isIso_map_biproduct_π _ i fun j hj ↦ hLR i j hj.symm _
      have h₂ : IsIso ((L i).map φ ≫ (L i).map (biproduct.π _ i)) := by
        rw [← (L i).map_comp, biproduct.lift_π]
        infer_instance
      have h₃ : IsIso ((L i).map φ) := IsIso.of_isIso_comp_right _ ((L i).map (biproduct.π _ i))
      exact h₃
    exact ⟨_, fun i ↦ (R i).obj_mem_essImage _, ⟨asIso φ⟩⟩

end CategoryTheory
