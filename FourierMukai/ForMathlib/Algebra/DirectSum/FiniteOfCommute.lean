/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.MvPolynomial.Commute
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite generation of a graded module under one more operator

Let $V = \bigoplus_n V_n$ and $W = \bigoplus_n W_n$ be $\mathbb{Z}$-graded modules over a
Noetherian ring $A$, with commuting operators of degree two $t_i$ ($i \in \iota$, $\iota$ finite)
on both and one more operator $t_0$ on $V$, and let $\rho\colon V \to W$ be a graded map commuting
with the $t_i$ whose kernel is contained in $t_0 V$.  If $V_n = 0$ for $n \ll 0$ and $W$ is
finitely generated over $A[t_i]$, then $V$ is finitely generated over $A[t_0, t_i]$.

This is the induction step in the proof that the Ext modules over a complete intersection are
finitely generated over the ring of cohomology operators.

## Main results

* `DirectSum.of_apply_eq_of_homogeneous`: the components of the image of an element under a
  homogeneous operator of degree two.
* `DirectSum.of_apply_mem_span_of_homogeneous`: over the polynomial ring on commuting operators
  of degree two, the span of homogeneous elements is a graded submodule.
* `DirectSum.exists_finset_homogeneous_forall_lmap_eq`: finitely many homogeneous elements of
  `V` whose span has the same image as `V`.
* `DirectSum.finite_mvPolynomial_of_ker_le_range`: the statement above.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, proof of Theorem 4.7
  (`thm:finite_generation`).

## Tags

graded module, finitely generated, cohomology operators
-/

open MvPolynomial

namespace DirectSum

variable {A : Type*} [CommRing A] {V W : ℤ → Type*} [∀ n, AddCommGroup (V n)]
  [∀ n, Module A (V n)] [∀ n, AddCommGroup (W n)] [∀ n, Module A (W n)]

/-- For an operator `F` on a graded module that raises degrees by two, the component of degree
`n` of `F v` is the image of the component of degree `n - 2` of `v`. -/
theorem of_apply_eq_of_homogeneous (F : Module.End A (⨁ n, V n))
    (hF : ∀ n (x : V n), ∃ y : V (n + 2), F (of V n x) = of V (n + 2) y) (v : ⨁ n, V n)
    (n : ℤ) : of V n ((F v) n) = F (of V (n - 2) (v (n - 2))) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    obtain ⟨y, hy⟩ := hF m x
    rw [hy]
    by_cases h : m + 2 = n
    · subst h
      have key : ∀ k, k = m → F (of V k ((of V m x) k)) = F (of V m x) := by
        rintro k rfl
        rw [of_eq_same]
      rw [of_eq_same, key (m + 2 - 2) (by lia), hy]
    · rw [of_eq_of_ne _ _ _ (Ne.symm h), of_eq_of_ne _ _ _ (by lia : n - 2 ≠ m)]
      simp
  | add v w hv hw => simp [hv, hw]

variable {ι : Type*}

section Graded

variable (T : ι → Module.End A (⨁ n, V n)) (hT : ∀ i j, Commute (T i) (T j))
  (hTdeg : ∀ i n (x : V n), ∃ y : V (n + 2), T i (of V n x) = of V (n + 2) y)

include hTdeg in
/-- If a submodule over the polynomial ring on commuting operators of degree two contains the
homogeneous components of `v`, it contains those of `p • v`. -/
theorem of_smul_apply_mem_of_homogeneous
    (N : letI := moduleOfCommute T hT; Submodule (MvPolynomial ι A) (⨁ n, V n))
    (p : MvPolynomial ι A) (v : ⨁ n, V n) (hv : ∀ n, of V n (v n) ∈ N) (n : ℤ) :
    letI := moduleOfCommute T hT
    of V n ((p • v) n) ∈ N := by
  let := moduleOfCommute T hT
  induction p using MvPolynomial.induction_on generalizing v n with
  | C r =>
    rw [moduleOfCommute_C_smul, DirectSum.smul_apply, ← lof_eq_of A, map_smul, lof_eq_of,
      ← moduleOfCommute_C_smul T hT]
    exact N.smul_mem _ (hv n)
  | add p q hp hq =>
    rw [add_smul, add_apply, map_add]
    exact N.add_mem (hp v hv n) (hq v hv n)
  | mul_X p i hp =>
    rw [mul_smul]
    refine hp _ (fun m ↦ ?_) n
    rw [moduleOfCommute_X_smul, of_apply_eq_of_homogeneous (T i) (hTdeg i),
      ← moduleOfCommute_X_smul T hT]
    exact N.smul_mem _ (hv _)

include hTdeg in
/-- Over the polynomial ring on commuting operators of degree two, the submodule spanned by a set
of homogeneous elements is graded: it contains the homogeneous components of its elements. -/
theorem of_apply_mem_span_of_homogeneous (H : Set (⨁ n, V n))
    (hH : ∀ g ∈ H, ∃ (m : ℤ) (x : V m), g = of V m x) (v : ⨁ n, V n)
    (hv : letI := moduleOfCommute T hT; v ∈ Submodule.span (MvPolynomial ι A) H) (n : ℤ) :
    letI := moduleOfCommute T hT
    of V n (v n) ∈ Submodule.span (MvPolynomial ι A) H := by
  let := moduleOfCommute T hT
  induction hv using Submodule.span_induction generalizing n with
  | mem v hv =>
    obtain ⟨m, x, rfl⟩ := hH v hv
    by_cases h : m = n
    · subst h
      rw [of_eq_same]
      exact Submodule.subset_span hv
    · rw [of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
      exact Submodule.zero_mem _
  | zero => simp
  | add v w _ _ hv hw =>
    rw [add_apply, map_add]
    exact Submodule.add_mem _ (hv n) (hw n)
  | smul p v _ hv => exact of_smul_apply_mem_of_homogeneous T hT hTdeg _ p v hv n

end Graded

/-- A graded submodule `N` of a graded module `V` with `V n = 0` for `n < n₀` contains every
homogeneous element of `V` if every element of `V` has the same image under a graded map `ρ` as an
element of `N` and every
homogeneous element of the kernel of `ρ` is the image, under an operator `F` preserving `N`, of a
homogeneous element of degree two less. -/
theorem of_mem_submodule_of_ker_le_range {P : Type*} [Semiring P] [Module P (⨁ n, V n)]
    (N : Submodule P (⨁ n, V n)) (hgr : ∀ v ∈ N, ∀ n, of V n (v n) ∈ N)
    (F : (⨁ n, V n) → ⨁ n, V n) (hF : ∀ v ∈ N, F v ∈ N) (ρ : ∀ n, V n →ₗ[A] W n)
    (hmod : ∀ v : ⨁ n, V n, ∃ x ∈ N, lmap ρ x = lmap ρ v)
    (hker : ∀ n (x : V n), ρ n x = 0 → ∃ y : V (n - 2), F (of V (n - 2) y) = of V n x)
    (n₀ : ℤ) (hV : ∀ n < n₀, Subsingleton (V n)) (d : ℤ) (x : V d) : of V d x ∈ N := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d < n₀ + k := ⟨(d - n₀ + 1).toNat, by lia⟩
  induction k generalizing d with
  | zero =>
    have := hV d (by lia)
    rw [Subsingleton.elim x 0, map_zero]
    exact N.zero_mem
  | succ k ih =>
    obtain ⟨y, hy, hyx⟩ := hmod (of V d x)
    have h0 : ρ d (x - y d) = 0 := by
      have := congrArg (fun z ↦ z d) hyx
      simp only [lmap_apply, of_eq_same] at this
      rw [map_sub, this, sub_self]
    obtain ⟨z, hz⟩ := hker d _ h0
    have hx : of V d x = of V d (y d) + F (of V (d - 2) z) := by
      rw [hz, map_sub, add_sub_cancel]
    rw [hx]
    exact N.add_mem (hgr y hy d) (hF _ (ih (d - 2) z (by lia)))

/-- For graded modules `V`, `W` over a Noetherian ring with commuting operators `T (some i)` on
`V` and `S i` on `W`, and a graded map `ρ` commuting with them, with `W` finitely generated over
the polynomial ring on the `S i`: there is a finite set `H` of homogeneous elements of `V` such
that every element of `V` has the same image under `ρ` as an element of the span of `H` over the
polynomial ring on the `T i`. -/
theorem exists_finset_homogeneous_forall_lmap_eq [IsNoetherianRing A] [Finite ι]
    (T : Option ι → Module.End A (⨁ n, V n)) (hT : ∀ i j, Commute (T i) (T j))
    (S : ι → Module.End A (⨁ n, W n)) (hS : ∀ i j, Commute (S i) (S j))
    (ρ : ∀ n, V n →ₗ[A] W n)
    (hρ : ∀ i v, lmap ρ (T (some i) v) = S i (lmap ρ v))
    (hW : letI := moduleOfCommute S hS; Module.Finite (MvPolynomial ι A) (⨁ n, W n)) :
    letI := moduleOfCommute T hT
    ∃ H : Finset (⨁ n, V n), (∀ g ∈ H, ∃ (m : ℤ) (x : V m), g = of V m x) ∧
      ∀ v : ⨁ n, V n, ∃ x ∈ Submodule.span (MvPolynomial (Option ι) A) (H : Set (⨁ n, V n)),
        lmap ρ x = lmap ρ v := by
  classical
  let := moduleOfCommute T hT
  let := moduleOfCommute S hS
  -- the image of `ρ` is a finitely generated submodule over the polynomial ring on the `S i`
  let I := submoduleOfCommute S hS (LinearMap.range (lmap ρ)) <| by
    rintro i _ ⟨v, rfl⟩
    exact ⟨T (some i) v, hρ i v⟩
  obtain ⟨t, ht⟩ : I.FG := IsNoetherian.noetherian I
  have hlift : ∀ w ∈ t, ∃ v, lmap ρ v = w := fun w hw ↦
    (mem_submoduleOfCommute S hS _ _ w).1 (ht ▸ Submodule.subset_span hw)
  choose! lift hlift' using hlift
  -- `N` is spanned by the homogeneous components of lifts of the generators
  let H : Finset (⨁ n, V n) := t.biUnion fun w ↦ (lift w).support.image fun n ↦ of V n (lift w n)
  let N : Submodule (MvPolynomial (Option ι) A) (⨁ n, V n) := Submodule.span _ (H : Set _)
  have hliftN : ∀ w ∈ t, lift w ∈ N := fun w hw ↦ by
    rw [← sum_support_of (lift w)]
    exact N.sum_mem fun n hn ↦
      Submodule.subset_span (Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_image.2 ⟨n, hn, rfl⟩⟩)
  have := isScalarTower_moduleOfCommute T hT
  let J := submoduleOfCommute S hS ((N.restrictScalars A).map (lmap ρ)) <| by
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨T (some i) x, moduleOfCommute_apply_mem T hT N _ hx, hρ i x⟩
  have hIJ : I ≤ J := by
    rw [← ht, Submodule.span_le]
    exact fun w hw ↦ (mem_submoduleOfCommute S hS _ _ w).2
      (Submodule.mem_map.2 ⟨lift w, hliftN w hw, hlift' w hw⟩)
  refine ⟨H, fun g hg ↦ ?_, fun v ↦ Submodule.mem_map.1 ((mem_submoduleOfCommute S hS _ _ _).1
    (hIJ ((mem_submoduleOfCommute S hS _ _ _).2 ⟨v, rfl⟩)))⟩
  obtain ⟨w, -, hg⟩ := Finset.mem_biUnion.1 hg
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hg
  exact ⟨m, _, rfl⟩

/-- Let `V` and `W` be `ℤ`-graded modules over a Noetherian ring `A`, with commuting operators of
degree two `T (some i)` on `V` and `S i` on `W`, for `i` in a finite type, and one more such
operator `T none` on `V`.  Let `ρ : V → W` be a graded map commuting with the operators indexed
by `i`, such that every homogeneous element of its kernel is in the image of `T none`.  If
`V n = 0` for `n < n₀` and `W` is finitely generated over the polynomial ring on the `S i`, then
`V` is finitely generated over the polynomial ring on the `T i`. -/
theorem finite_mvPolynomial_of_ker_le_range [IsNoetherianRing A] [Finite ι]
    (T : Option ι → Module.End A (⨁ n, V n)) (hT : ∀ i j, Commute (T i) (T j))
    (hTdeg : ∀ i n (x : V n), ∃ y : V (n + 2), T i (of V n x) = of V (n + 2) y)
    (S : ι → Module.End A (⨁ n, W n)) (hS : ∀ i j, Commute (S i) (S j))
    (ρ : ∀ n, V n →ₗ[A] W n)
    (hρ : ∀ i v, lmap ρ (T (some i) v) = S i (lmap ρ v))
    (hker : ∀ n (x : V n), ρ n x = 0 → ∃ y : V (n - 2), T none (of V (n - 2) y) = of V n x)
    (n₀ : ℤ) (hV : ∀ n < n₀, Subsingleton (V n))
    (hW : letI := moduleOfCommute S hS; Module.Finite (MvPolynomial ι A) (⨁ n, W n)) :
    letI := moduleOfCommute T hT
    Module.Finite (MvPolynomial (Option ι) A) (⨁ n, V n) := by
  classical
  let := moduleOfCommute T hT
  obtain ⟨H, hH, hmod⟩ := exists_finset_homogeneous_forall_lmap_eq T hT S hS ρ hρ hW
  refine ⟨H, top_le_iff.1 fun v _ ↦ ?_⟩
  rw [← sum_support_of v]
  exact Submodule.sum_mem _ fun n _ ↦
    of_mem_submodule_of_ker_le_range _
      (fun v hv n ↦ of_apply_mem_span_of_homogeneous T hT hTdeg H hH v hv n)
      (T none) (fun _ ↦ moduleOfCommute_apply_mem T hT _ none) ρ hmod hker n₀ hV n _

end DirectSum
