/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineBundleChart
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.PartnerMatrix
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.SurfaceCharts

/-!
# The charts of the determinantal partners at the vertex

Let $A$ be the matrix of the determinantal partners. Over $x_3 = 1$ the first surface consists of
the solutions $(x, l)$ of $A(x) l = 0$ and the second one of those of $A(x)^T l = 0$, where $l$ is a
point of $\mathbf{P}^1$. This file determines the rings of functions of the four charts $l_i = 1$:
they are quotients of polynomial rings.

## Main definitions

* `DCAG.DeterminantalPartners.coordinateVector`: a point of the affine space in coordinates.
* `DCAG.DeterminantalPartners.regularChartEquation`: the equation of the chart $l_0 = 1$ of
  the first surface.
* `DCAG.DeterminantalPartners.transposeChartEquation`: the equation of the chart $l_1 = 1$
  of the second surface.

## Main results

* `DCAG.DeterminantalPartners.isUniversalSolution_regularChart`,
  `DCAG.DeterminantalPartners.isUniversalSolution_singularChart`: the charts of the first
  surface.
* `DCAG.DeterminantalPartners.isUniversalSolution_nonNormalChart`,
  `DCAG.DeterminantalPartners.isUniversalSolution_transposeChart`: the charts of the second
  surface.
-/

@[expose] public noncomputable section

open MvPolynomial DCAG.RelativeProj

universe u

namespace DCAG.DeterminantalPartners

/-- The elements `a`, `b`, `c`, `d` as a function on the indices of the coordinates. -/
def coordinateVector {R : Type*} (a b c d : R) (n : CoordinateIndex.{u}) : R := ![a, b, c, d] n.down

variable (k : Type u) [Field k]

/-- The equation $(s_1^2 + s_2^2)^2 t^3 + s_1$ of the first surface on the chart $x_3 = l_0 = 1$, in
the variables $t = l_1, s_1, s_2$. An abbreviation, so that `simp` computes with the polynomial. -/
abbrev regularChartEquation : MvPolynomial (Fin 3) k :=
  (X 1 ^ 2 + X 2 ^ 2) ^ 2 * X 0 ^ 3 + X 1

/-- The equation $t s_2^2 = (1 - t^3) s_0^2$ of the second surface on the chart $x_3 = l_1 = 1$, in
the variables $s_2, t = l_0, s_0$. An abbreviation, so that `simp` computes with the polynomial. -/
abbrev transposeChartEquation : MvPolynomial (Fin 3) k :=
  -X 1 * X 0 ^ 2 + (1 - X 1 ^ 3) * X 2 ^ 2

section Criterion

variable {k} {j : CoordinateIndex.{u}} {i : Fin 2} {m : ℕ} {G : Set (MvPolynomial (Fin m) k)}
  (sel : Fin m → CoordinateIndex.{u} ⊕ Fin 2) (px : CoordinateIndex.{u} → MvPolynomial (Fin m) k)
  (pl : Fin 2 → MvPolynomial (Fin m) k) (hx : px j = 1) (hl : pl i = 1)
  (hsel : ∀ n, Sum.elim px pl (sel n) = X n)

include hx hl hsel

/-- A criterion for the ring of functions of a chart of the first surface. -/
private theorem isUniversalSolution_partnerMatrix
    (hrel : let q := Ideal.Quotient.mk (Ideal.span G)
      q (px ⟨0⟩) * q (pl 0) - (q (px ⟨1⟩) ^ 2 + q (px ⟨2⟩) ^ 2) * q (pl 1) = 0 ∧
        q (px ⟨1⟩) * q (pl 0) + q (px ⟨0⟩) ^ 2 * q (pl 1) = 0)
    (hG : ∀ {C : Type u} [CommRing C] (s' : k →+* C) (x' : CoordinateIndex.{u} → C)
      (l' : Fin 2 → C), x' j = 1 → l' i = 1 →
        x' ⟨0⟩ * l' 0 - (x' ⟨1⟩ ^ 2 + x' ⟨2⟩ ^ 2) * l' 1 = 0 →
        x' ⟨1⟩ * l' 0 + x' ⟨0⟩ ^ 2 * l' 1 = 0 →
      (∀ g ∈ G, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) g = 0) ∧
      (∀ n, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) (px n) = x' n) ∧
      ∀ n, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) (pl n) = l' n) :
    IsUniversalSolution partnerMatrix j i ((Ideal.Quotient.mk (Ideal.span G)).comp C)
      (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (px n))
      (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (pl n)) :=
  .of_quotient G sel px pl hx hl ((partnerMatrix_relations_iff _ fun n ↦
    Ideal.Quotient.mk (Ideal.span G) (pl n)).2 hrel) hsel fun s' x' l' h1 h2 h3 ↦
      have h := (partnerMatrix_relations_iff _ _).1 h3
      hG s' x' l' h1 h2 h.1 h.2

/-- A criterion for the ring of functions of a chart of the second surface. -/
private theorem isUniversalSolution_partnerMatrix_transpose
    (hrel : let q := Ideal.Quotient.mk (Ideal.span G)
      q (px ⟨0⟩) * q (pl 0) + q (px ⟨1⟩) * q (pl 1) = 0 ∧
        -(q (px ⟨1⟩) ^ 2 + q (px ⟨2⟩) ^ 2) * q (pl 0) + q (px ⟨0⟩) ^ 2 * q (pl 1) = 0)
    (hG : ∀ {C : Type u} [CommRing C] (s' : k →+* C) (x' : CoordinateIndex.{u} → C)
      (l' : Fin 2 → C), x' j = 1 → l' i = 1 → x' ⟨0⟩ * l' 0 + x' ⟨1⟩ * l' 1 = 0 →
        -(x' ⟨1⟩ ^ 2 + x' ⟨2⟩ ^ 2) * l' 0 + x' ⟨0⟩ ^ 2 * l' 1 = 0 →
      (∀ g ∈ G, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) g = 0) ∧
      (∀ n, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) (px n) = x' n) ∧
      ∀ n, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) (pl n) = l' n) :
    IsUniversalSolution partnerMatrix.transpose j i ((Ideal.Quotient.mk (Ideal.span G)).comp C)
      (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (px n))
      (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (pl n)) :=
  .of_quotient G sel px pl hx hl ((partnerMatrix_transpose_relations_iff _ fun n ↦
    Ideal.Quotient.mk (Ideal.span G) (pl n)).2 hrel) hsel fun s' x' l' h1 h2 h3 ↦
      have h := (partnerMatrix_transpose_relations_iff _ _).1 h3
      hG s' x' l' h1 h2 h.1 h.2

end Criterion

/-- **The chart $x_3 = l_0 = 1$ of the first surface** is the surface $(s_1^2 + s_2^2)^2 t^3 = -s_1$
in the affine space, where $t = l_1$. -/
theorem isUniversalSolution_regularChart :
    IsUniversalSolution (B := MvPolynomial (Fin 3) k ⧸ Ideal.span {regularChartEquation k})
      partnerMatrix (⟨3⟩ : CoordinateIndex.{u}) 0 ((Ideal.Quotient.mk _).comp C)
      (fun n ↦ Ideal.Quotient.mk _
        (coordinateVector ((X 1 ^ 2 + X 2 ^ 2) * X 0) (X 1) (X 2) 1 n))
      (fun n ↦ Ideal.Quotient.mk _ ((![1, X 0] : Fin 2 → _) n)) := by
  have h := Ideal.Quotient.mk_singleton_self (regularChartEquation k)
  simp only [map_add, map_mul, map_pow] at h
  refine isUniversalSolution_partnerMatrix ![.inr 1, .inl ⟨1⟩, .inl ⟨2⟩] _ _ rfl rfl ?_ ?_ ?_
  · intro n
    fin_cases n <;> rfl
  · simp only [coordinateVector, Matrix.cons_val, map_add, map_mul, map_pow, map_one]
    exact ⟨by ring, by linear_combination h⟩
  · intro C _ s' x' l' h1 h2 h3 h4
    simp only [h2] at h3 h4
    have h5 : (x' ⟨1⟩ ^ 2 + x' ⟨2⟩ ^ 2) * l' 1 = x' ⟨0⟩ := by linear_combination -h3
    simp only [Set.mem_singleton_iff, forall_eq, forall_coordinateIndex, Fin.forall_fin_two,
      coordinateVector, Matrix.cons_val, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
      Sum.elim_inl, Sum.elim_inr, h1, h2, and_true]
    rw [← h5] at h4
    exact ⟨by linear_combination h4, h5⟩

/-- **The chart $x_3 = l_1 = 1$ of the first surface** is the surface $s_0 t = s_1^2 + s_2^2$,
$s_1 t = -s_0^2$ in the affine space, where $t = l_0$. -/
theorem isUniversalSolution_singularChart :
    IsUniversalSolution
      (B := MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k)))
      partnerMatrix (⟨3⟩ : CoordinateIndex.{u}) 1 ((Ideal.Quotient.mk _).comp C)
      (fun n ↦ Ideal.Quotient.mk _ (coordinateVector (X 0) (X 1) (X 2) 1 n))
      (fun n ↦ Ideal.Quotient.mk _ ((![X 3, 1] : Fin 2 → _) n)) := by
  have g (r : Fin 2) : Ideal.Quotient.mk (Ideal.span (Set.range (singularChartEquation k)))
      (singularChartEquation k r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have g₀ := g 0
  have g₁ := g 1
  simp only [Matrix.cons_val, map_add, map_sub, map_mul, map_pow] at g₀ g₁
  refine isUniversalSolution_partnerMatrix ![.inl ⟨0⟩, .inl ⟨1⟩, .inl ⟨2⟩, .inr 0] _ _ rfl rfl
    ?_ ?_ ?_
  · intro n
    fin_cases n <;> rfl
  · simp only [coordinateVector, Matrix.cons_val, map_one]
    exact ⟨by linear_combination g₀, by linear_combination g₁⟩
  · intro C _ s' x' l' h1 h2 h3 h4
    simp only [h2] at h3 h4
    simp only [Set.forall_mem_range, forall_coordinateIndex, Fin.forall_fin_two, coordinateVector,
      Matrix.cons_val, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
      Sum.elim_inl, Sum.elim_inr, h1, h2, and_true]
    exact ⟨by linear_combination h3, by linear_combination h4⟩

/-- **The chart $x_3 = l_0 = 1$ of the second surface** is the surface $s_2^2 = (t^3 - 1) s_1^2$ in
the affine space, where $t = l_1$. -/
theorem isUniversalSolution_nonNormalChart :
    IsUniversalSolution (B := MvPolynomial (Fin 3) k ⧸ Ideal.span {nonNormalChartEquation k})
      partnerMatrix.transpose (⟨3⟩ : CoordinateIndex.{u}) 0 ((Ideal.Quotient.mk _).comp C)
      (fun n ↦ Ideal.Quotient.mk _ (coordinateVector (-(X 2 * X 1)) (X 2) (X 0) 1 n))
      (fun n ↦ Ideal.Quotient.mk _ ((![1, X 1] : Fin 2 → _) n)) := by
  have h := Ideal.Quotient.mk_singleton_self (nonNormalChartEquation k)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at h
  refine isUniversalSolution_partnerMatrix_transpose ![.inl ⟨2⟩, .inr 1, .inl ⟨1⟩] _ _ rfl rfl
    ?_ ?_ ?_
  · intro n
    fin_cases n <;> rfl
  · simp only [coordinateVector, Matrix.cons_val, map_mul, map_one, map_neg]
    exact ⟨by ring, by linear_combination h⟩
  · intro C _ s' x' l' h1 h2 h3 h4
    simp only [h2] at h3 h4
    have h5 : -(x' ⟨1⟩ * l' 1) = x' ⟨0⟩ := by linear_combination -h3
    simp only [Set.mem_singleton_iff, forall_eq, forall_coordinateIndex, Fin.forall_fin_two,
      coordinateVector, Matrix.cons_val, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_one, eval₂_neg, Sum.elim_inl, Sum.elim_inr, h1, h2, and_true]
    rw [← h5] at h4
    exact ⟨by linear_combination h4, h5⟩

/-- **The chart $x_3 = l_1 = 1$ of the second surface** is the surface $t s_2^2 = (1 - t^3) s_0^2$
in the affine space, where $t = l_0$. -/
theorem isUniversalSolution_transposeChart :
    IsUniversalSolution (B := MvPolynomial (Fin 3) k ⧸ Ideal.span {transposeChartEquation k})
      partnerMatrix.transpose (⟨3⟩ : CoordinateIndex.{u}) 1 ((Ideal.Quotient.mk _).comp C)
      (fun n ↦ Ideal.Quotient.mk _ (coordinateVector (X 2) (-(X 2 * X 1)) (X 0) 1 n))
      (fun n ↦ Ideal.Quotient.mk _ ((![X 1, 1] : Fin 2 → _) n)) := by
  have h := Ideal.Quotient.mk_singleton_self (transposeChartEquation k)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at h
  refine isUniversalSolution_partnerMatrix_transpose ![.inl ⟨2⟩, .inr 0, .inl ⟨0⟩] _ _ rfl rfl
    ?_ ?_ ?_
  · intro n
    fin_cases n <;> rfl
  · simp only [coordinateVector, Matrix.cons_val, map_mul, map_one, map_neg]
    exact ⟨by ring, by linear_combination h⟩
  · intro C _ s' x' l' h1 h2 h3 h4
    simp only [h2] at h3 h4
    have h5 : -(x' ⟨0⟩ * l' 0) = x' ⟨1⟩ := by linear_combination -h3
    simp only [Set.mem_singleton_iff, forall_eq, forall_coordinateIndex, Fin.forall_fin_two,
      coordinateVector, Matrix.cons_val, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_one, eval₂_neg, Sum.elim_inl, Sum.elim_inr, h1, h2, and_true, true_and]
    rw [← h5] at h4
    exact ⟨by linear_combination h4, h5⟩

end DCAG.DeterminantalPartners
