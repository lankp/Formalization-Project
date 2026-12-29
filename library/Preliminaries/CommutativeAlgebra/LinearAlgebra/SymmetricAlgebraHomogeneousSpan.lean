/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Homogeneous generators of a graded module over a symmetric algebra

Let $V$ be a module over a commutative semiring $R$ and $\bigoplus_{n \in \mathbb{Z}} N_n$ a graded
module over $\operatorname{Sym}_R(V)$ on which $V$ raises degrees by $e$.

## Main definitions

* `SymmetricAlgebra.homogeneousSpan`: the span of the products of given homogeneous elements with
  the elements of $\operatorname{Sym}^m_R(V)$ of the appropriate degrees.

## Main results

* `SymmetricAlgebra.exists_homogeneous_span_eq_top`: if $\bigoplus_n N_n$ is a finite module over
  $\operatorname{Sym}_R(V)$, then it has finitely many homogeneous generators whose products with
  the elements of $\operatorname{Sym}^m_R(V)$ of the appropriate degrees span each $N_n$ over $R$.

## Implementation notes

The module $\operatorname{Sym}^m_R(V)$ is the $m$-th power of the submodule $V$ of
$\operatorname{Sym}_R(V)$.

## Tags

symmetric algebra, graded module, finite generation
-/

@[expose] public section

open DirectSum

namespace SymmetricAlgebra

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℤ → Type*}
  [∀ n, AddCommMonoid (N n)] [∀ n, Module R (N n)]
  [Module (SymmetricAlgebra R V) (⨁ n, N n)] {J : Type*} (e : ℤ) (d : J → ℤ)
  (y : ∀ j, N (d j))

/-- The $R$-submodule of $N_n$ spanned by the products of the elements $y_j \in N_{d_j}$ with
elements of $\operatorname{Sym}^m_R(V)$ for $d_j + me = n$. -/
def homogeneousSpan (n : ℤ) : Submodule R (N n) :=
  Submodule.span R {z | ∃ (j : J) (m : ℕ) (p : SymmetricAlgebra R V),
    p ∈ LinearMap.range (ι R V) ^ m ∧ d j + m * e = n ∧ of N n z = p • of N (d j) (y j)}

/-- The $R$-submodule of $\bigoplus_n N_n$ of the elements whose component of each degree $n$ lies
in `homogeneousSpan`. -/
def homogeneousSpanSum : Submodule R (⨁ n, N n) :=
  ⨅ n, (homogeneousSpan (V := V) e d y n).comap (component R ℤ N n)

variable {e d y}

/-- A submodule contains `homogeneousSpan` if it contains the products which span it. -/
theorem homogeneousSpan_le_iff {n : ℤ} {P : Submodule R (N n)} :
    homogeneousSpan (V := V) e d y n ≤ P ↔ ∀ (j : J) (m : ℕ) (p : SymmetricAlgebra R V) (z : N n),
      p ∈ LinearMap.range (ι R V) ^ m → d j + m * e = n → of N n z = p • of N (d j) (y j) →
        z ∈ P :=
  Submodule.span_le.trans
    ⟨fun h j m p _ hp hn hz ↦ h ⟨j, m, p, hp, hn, hz⟩, fun h _ ⟨j, m, p, hp, hn, hz⟩ ↦
      h j m p _ hp hn hz⟩

/-- An element of $\bigoplus_n N_n$ lies in `homogeneousSpanSum` if and only if its component of
each degree $n$ lies in `homogeneousSpan`. -/
theorem mem_homogeneousSpanSum {v : ⨁ n, N n} :
    v ∈ homogeneousSpanSum (R := R) (V := V) e d y ↔
      ∀ n, v n ∈ homogeneousSpan (R := R) (V := V) e d y n :=
  Submodule.mem_iInf _

/-- An element of $N_n$ that lies in `homogeneousSpan` lies in `homogeneousSpanSum` as an element of
$\bigoplus_n N_n$. -/
theorem of_mem_homogeneousSpanSum {n : ℤ} {x : N n}
    (hx : x ∈ homogeneousSpan (R := R) (V := V) e d y n) :
    of N n x ∈ homogeneousSpanSum (R := R) (V := V) e d y :=
  mem_homogeneousSpanSum.2 fun m ↦ by
    obtain rfl | h := eq_or_ne n m
    · rwa [of_eq_same]
    · rw [of_eq_of_ne _ _ _ h.symm]
      exact zero_mem _

/-- The generators $y_j \in N_{d_j}$ lie in `homogeneousSpanSum`. -/
theorem of_generator_mem_homogeneousSpanSum (j : J) :
    of N (d j) (y j) ∈ homogeneousSpanSum (R := R) (V := V) e d y :=
  of_mem_homogeneousSpanSum (Submodule.subset_span ⟨j, 0, 1, by simp, by simp, by simp⟩)

variable (act : ∀ n, V →ₗ[R] N n →ₗ[R] N (n + e))
  (hact : ∀ (v : V) (n : ℤ) (x : N n),
    ι R V v • of N n x = of N (n + e) (act n v x))

include act hact

/-- If each $w \in V$ sends $N_n$ to $N_{n+e}$, then `homogeneousSpanSum` is stable under the
multiplication by the elements of $V$. -/
theorem ι_smul_mem_homogeneousSpanSum (w : V) {v : ⨁ n, N n}
    (hv : v ∈ homogeneousSpanSum (R := R) (V := V) e d y) :
    ι R V w • v ∈ homogeneousSpanSum (R := R) (V := V) e d y := by
  classical
  have h (n : ℤ) (x : N n) (hx : x ∈ homogeneousSpan (R := R) (V := V) e d y n) :
      act n w x ∈ homogeneousSpan (R := R) (V := V) e d y (n + e) := by
    refine (Submodule.span_le (p := (homogeneousSpan e d y (n + e)).comap (act n w))).2 ?_ hx
    rintro z ⟨j, m, p, hp, hn, hz⟩
    refine Submodule.subset_span ⟨j, m + 1, ι R V w * p, ?_, by push_cast; lia, ?_⟩
    · rw [pow_succ']
      exact Submodule.mul_mem_mul ⟨w, rfl⟩ hp
    · rw [← hact, hz, mul_smul]
  rw [← DirectSum.sum_support_of v, Finset.smul_sum]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rw [hact]
  exact of_mem_homogeneousSpanSum (h n _ (mem_homogeneousSpanSum.1 hv n))

/-- If each $w \in V$ sends $N_n$ to $N_{n+e}$, then `homogeneousSpanSum` is stable under the
multiplication by the elements of $\operatorname{Sym}_R(V)$. -/
theorem smul_mem_homogeneousSpanSum [IsScalarTower R (SymmetricAlgebra R V) (⨁ n, N n)]
    (p : SymmetricAlgebra R V) {v : ⨁ n, N n}
    (hv : v ∈ homogeneousSpanSum (R := R) (V := V) e d y) :
    p • v ∈ homogeneousSpanSum (R := R) (V := V) e d y := by
  induction p using SymmetricAlgebra.induction generalizing v with
  | algebraMap r => rw [algebraMap_smul]; exact Submodule.smul_mem _ r hv
  | ι w => exact ι_smul_mem_homogeneousSpanSum act hact w hv
  | mul p q hp hq => rw [mul_smul]; exact hp (hq hv)
  | add p q hp hq => rw [add_smul]; exact add_mem (hp hv) (hq hv)

/-- Let $\bigoplus_n N_n$ be a graded module over $\operatorname{Sym}_R(V)$ on which $V$ raises
degrees by $e$.  If it is a finite module, then there are finitely many homogeneous elements
$y_j \in N_{d_j}$ such that each $N_n$ is spanned over $R$ by the products of the $y_j$ with
elements of $\operatorname{Sym}^m_R(V)$ for $d_j + me = n$. -/
theorem exists_homogeneous_span_eq_top
    [IsScalarTower R (SymmetricAlgebra R V) (⨁ n, N n)]
    [Module.Finite (SymmetricAlgebra R V) (⨁ n, N n)] :
    ∃ (r : ℕ) (d : Fin r → ℤ) (y : ∀ j, N (d j)), ∀ n : ℤ,
      homogeneousSpan (R := R) (V := V) e d y n = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := SymmetricAlgebra R V) (M := ⨁ n, N n)
  let T : Finset (Σ n, N n) := s.biUnion fun v ↦ v.support.image fun n ↦ ⟨n, v n⟩
  let c : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨T.card, fun j ↦ (c j).1.1, fun j ↦ (c j).1.2, fun n ↦ eq_top_iff.2 fun x _ ↦ ?_⟩
  have key (v : ⨁ n, N n) : v ∈ homogeneousSpanSum (R := R) (V := V) e
      (fun j ↦ (c j).1.1) (fun j ↦ (c j).1.2) := by
    have hv : v ∈ Submodule.span (SymmetricAlgebra R V) (s : Set (⨁ n, N n)) :=
      hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rw [← DirectSum.sum_support_of v]
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hT : (⟨n, v n⟩ : Σ n, N n) ∈ T :=
        Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image_of_mem _ hn⟩
      have h := of_generator_mem_homogeneousSpanSum (R := R) (V := V) (e := e)
        (d := fun j ↦ (c j).1.1) (y := fun j ↦ (c j).1.2) (c.symm ⟨_, hT⟩)
      rwa [Equiv.apply_symm_apply] at h
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul p v _ hv => exact smul_mem_homogeneousSpanSum act hact p hv
  have h := mem_homogeneousSpanSum.1 (key (of N n x)) n
  rwa [of_eq_same] at h

end SymmetricAlgebra
