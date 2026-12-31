/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/SignedKoszul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The Koszul complex of a sequence

Let `f₀, …, f_{m-1}` be elements of a commutative ring `B`.  The Koszul complex has in degree `j`
the functions on the subsets of `{0, …, m-1}` with `j` elements, and the differential
`(d c)(t) = ∑_{k ∈ t} ε(k, t ∖ k) f_k c(t ∖ k)` with the sign `ε(k, s) = (-1)ⁱ`, where `i` is the
number of elements of `s` below `k`.  If some `fᵢ` is `1`, then the complex is exact.

## Main definitions

* `koszulSign`: the sign `ε(k, s)`.
* `koszulIndex`: the subsets with `j` elements.
* `koszulDiffFun`: the differential.
* `koszulHtpyFun`: the contraction with a coordinate.
* `koszulRatioCoeff`: the matrix of the differential.

## Main results

* `koszulDiffFun_koszulHtpyFun`: the contraction is a homotopy of the identity with zero if
  `fᵢ = 1`.
* `exists_sum_koszulRatioCoeff_eq`: the exactness.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BQS
-/

@[expose] public section

universe u

namespace DCAG.AlgebraicGeometry.ProjKoszulComplex

variable {m : ℕ} {B : Type u} [CommRing B]

/-! ### The Koszul sign -/

/-- The sign `(-1)ⁱ`, where `i` is the number of elements of `s` below `k`. -/
def koszulSign (k : Fin m) (s : Finset (Fin m)) : ℤ :=
  (-1) ^ (s.filter fun l ↦ l < k).card

/-- The square of the sign is one. -/
theorem koszulSign_mul_self (k : Fin m) (s : Finset (Fin m)) :
    koszulSign k s * koszulSign k s = 1 := by
  rw [koszulSign, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- The square of the sign is one in every commutative ring. -/
theorem cast_koszulSign_mul_self (k : Fin m) (s : Finset (Fin m)) :
    ((koszulSign k s : ℤ) : B) * ((koszulSign k s : ℤ) : B) = 1 := by
  rw [← Int.cast_mul, koszulSign_mul_self, Int.cast_one]

/-- A new element that is not below `k` does not change the sign of `k`. -/
theorem koszulSign_insert_of_not_lt {k b : Fin m} (s : Finset (Fin m)) (h : ¬ b < k) :
    koszulSign k (insert b s) = koszulSign k s := by
  rw [koszulSign, koszulSign, Finset.filter_insert, ite_eq_right h]

/-- A new element below `k` changes the sign of `k`. -/
theorem koszulSign_insert_of_lt {k b : Fin m} {s : Finset (Fin m)} (h : b < k) (hb : b ∉ s) :
    koszulSign k (insert b s) = - koszulSign k s := by
  rw [koszulSign, koszulSign, Finset.filter_insert, ite_eq_left h,
    Finset.card_insert_of_notMem (fun hc ↦ hb (Finset.mem_filter.1 hc).1), pow_succ]
  ring

/-- The two orders of inserting two elements have opposite signs, as products. -/
theorem koszulSign_insert_mul_koszulSign_insert {i k : Fin m} (hik : i ≠ k)
    {s : Finset (Fin m)} (hi : i ∉ s) (hk : k ∉ s) :
    koszulSign i (insert k s) * koszulSign k (insert i s) =
      -(koszulSign i s * koszulSign k s) := by
  rcases lt_or_gt_of_ne hik with h | h
  · rw [koszulSign_insert_of_not_lt s (not_lt_of_gt h), koszulSign_insert_of_lt h hi]
    ring
  · rw [koszulSign_insert_of_lt h hk, koszulSign_insert_of_not_lt s (not_lt_of_gt h)]
    ring

/-- The two orders of inserting two elements have opposite signs. -/
theorem koszulSign_pair_add_eq_zero {i i' : Fin m} (hii' : i ≠ i') {s : Finset (Fin m)}
    (hi : i ∉ s) (hi' : i' ∉ s) :
    koszulSign i s * koszulSign i' (insert i s) +
      koszulSign i' s * koszulSign i (insert i' s) = 0 := by
  linear_combination (koszulSign i' s * koszulSign i' (insert i s)) *
      koszulSign_insert_mul_koszulSign_insert hii' hi hi' -
    (koszulSign i' s * koszulSign i (insert i' s)) * koszulSign_mul_self i' (insert i s) -
    (koszulSign i s * koszulSign i' (insert i s)) * koszulSign_mul_self i' s

/-! ### Cochains -/

/-- The subsets of `{0, …, m-1}` with `j` elements. -/
abbrev koszulIndex (m : ℕ) (j : ℤ) := {s : Finset (Fin m) // (s.card : ℤ) = j}

/-- A subset with `j + 1` elements without one of its elements. -/
def koszulErase {j : ℤ} (t : koszulIndex m (j + 1)) {k : Fin m} (hk : k ∈ t.1) :
    koszulIndex m j :=
  ⟨t.1.erase k, by
    rw [Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.card_pos.2 ⟨k, hk⟩), Nat.cast_one, t.2]
    ring⟩

/-- A subset with `j` elements together with a new element. -/
def koszulInsert {j : ℤ} (s : koszulIndex m j) {k : Fin m} (hk : k ∉ s.1) :
    koszulIndex m (j + 1) :=
  ⟨insert k s.1, by rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, s.2]⟩

/-- A function on the subsets with `j` elements, extended by zero to all subsets. -/
def koszulExtend {j : ℤ} (c : koszulIndex m j → B) (s : Finset (Fin m)) : B :=
  if h : (s.card : ℤ) = j then c ⟨s, h⟩ else 0

/-- The extension by zero agrees with the function on the subsets with `j` elements. -/
theorem koszulExtend_apply {j : ℤ} (c : koszulIndex m j → B) (s : koszulIndex m j) :
    koszulExtend c s.1 = c s :=
  dite_eq_left s.2

/-- The extension by zero is zero on the subsets that do not have `j` elements. -/
theorem koszulExtend_of_ne {j : ℤ} (c : koszulIndex m j → B) {s : Finset (Fin m)}
    (h : (s.card : ℤ) ≠ j) : koszulExtend c s = 0 :=
  dite_eq_right h

/-- The extension by zero at `t ∖ k` is the value of the function at `t ∖ k`. -/
theorem koszulExtend_erase {j : ℤ} (c : koszulIndex m j → B) (t : koszulIndex m (j + 1))
    {k : Fin m} (hk : k ∈ t.1) : koszulExtend c (t.1.erase k) = c (koszulErase t hk) :=
  koszulExtend_apply c (koszulErase t hk)

/-! ### The differential and the contraction -/

/-- The Koszul differential `(d c)(t) = ∑_{k ∈ t} ε(k, t ∖ k) f_k c(t ∖ k)`. -/
def koszulDiffFun (f : Fin m → B) (c : Finset (Fin m) → B) (t : Finset (Fin m)) : B :=
  ∑ k ∈ t, ((koszulSign k (t.erase k) : ℤ) : B) * f k * c (t.erase k)

/-- The contraction with the `i`-th coordinate: `(h c)(s) = ε(i, s) c(s ∪ i)` for `i ∉ s`, and zero
otherwise. -/
def koszulHtpyFun (i : Fin m) (c : Finset (Fin m) → B) (s : Finset (Fin m)) : B :=
  if i ∈ s then 0 else ((koszulSign i s : ℤ) : B) * c (insert i s)

/-- The matrix entry of the Koszul differential at `s` and `t`: it is `ε(k, s) f_k` for `t = s ∪ k`,
and zero otherwise. -/
def koszulRatioCoeff (f : Fin m → B) {j : ℤ} (s : koszulIndex m j)
    (t : koszulIndex m (j + 1)) : B :=
  ∑ k : Fin m, if t.1 = insert k s.1 ∧ k ∉ s.1 then ((koszulSign k s.1 : ℤ) : B) * f k else 0

/-- The matrix entry at `s` and `s ∪ k` is `ε(k, s) f_k`. -/
theorem koszulRatioCoeff_eq (f : Fin m → B) {j : ℤ} (s : koszulIndex m j)
    (t : koszulIndex m (j + 1)) {k : Fin m} (hk : k ∉ s.1) (ht : t.1 = insert k s.1) :
    koszulRatioCoeff f s t = ((koszulSign k s.1 : ℤ) : B) * f k := by
  classical
  refine Eq.trans (Finset.sum_eq_single_of_mem k (Finset.mem_univ k) ?_) (ite_eq_left ⟨ht, hk⟩)
  intro b _ hb
  refine ite_eq_right fun h ↦ hb ?_
  have hbt : b ∈ insert k s.1 := ht ▸ h.1 ▸ Finset.mem_insert_self b s.1
  exact (Finset.mem_insert.1 hbt).resolve_right h.2

/-- The matrix entry at `s` and `t` is zero if `t` is not `s` with a new element. -/
theorem koszulRatioCoeff_eq_zero (f : Fin m → B) {j : ℤ} (s : koszulIndex m j)
    (t : koszulIndex m (j + 1)) (h : ∀ k : Fin m, k ∉ s.1 → t.1 ≠ insert k s.1) :
    koszulRatioCoeff f s t = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hc ↦ h k hc.2 hc.1

/-- The matrix describes the Koszul differential. -/
theorem sum_koszulRatioCoeff_mul (f : Fin m → B) {j : ℤ} (c : koszulIndex m j → B)
    (t : koszulIndex m (j + 1)) :
    ∑ s : koszulIndex m j, koszulRatioCoeff f s t * c s =
      koszulDiffFun f (koszulExtend c) t := by
  classical
  have h1 : ∀ s : koszulIndex m j, koszulRatioCoeff f s t * c s =
      ∑ k : Fin m, if t.1 = insert k s.1 ∧ k ∉ s.1 then
        ((koszulSign k s.1 : ℤ) : B) * f k * c s else 0 :=
    fun s ↦ by simp only [koszulRatioCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦ h1 s, Finset.sum_comm, koszulDiffFun]
  refine (Finset.sum_subset (Finset.subset_univ t.1) ?_).symm.trans ?_
  · intro k _ hk
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right ?_
    exact fun h ↦ hk (h.1 ▸ Finset.mem_insert_self k s.1)
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    refine (Finset.sum_eq_single_of_mem (koszulErase t hk) (Finset.mem_univ _) ?_).trans ?_
    · intro s _ hs
      refine ite_eq_right fun h ↦ hs (Subtype.ext ?_)
      change s.1 = t.1.erase k
      rw [h.1, Finset.erase_insert h.2]
    · refine Eq.trans (ite_eq_left ⟨(Finset.insert_erase hk).symm,
        Finset.notMem_erase k t.1⟩) ?_
      exact congrArg (fun b : B ↦ ((koszulSign k (t.1.erase k) : ℤ) : B) * f k * b)
        (koszulExtend_erase c t hk).symm

/-- The value of the differential at `t` depends only on the values at the subsets `t ∖ k`. -/
theorem koszulDiffFun_congr (f : Fin m → B) {c c' : Finset (Fin m) → B} (t : Finset (Fin m))
    (h : ∀ k ∈ t, c (t.erase k) = c' (t.erase k)) :
    koszulDiffFun f c t = koszulDiffFun f c' t :=
  Finset.sum_congr rfl fun k hk ↦ congrArg _ (h k hk)

/-- For `i ∉ t` the terms of `d h` and `h d` at `t` with `k ∈ t` cancel. -/
private theorem sum_koszulSign_erase_add_eq_zero (f : Fin m → B) {i : Fin m}
    (c : Finset (Fin m) → B) {t : Finset (Fin m)} (hit : i ∉ t) :
    (∑ k ∈ t, ((koszulSign k (t.erase k) : ℤ) : B) * f k *
      (((koszulSign i (t.erase k) : ℤ) : B) * c (insert i (t.erase k)))) +
    ((koszulSign i t : ℤ) : B) * ∑ k ∈ t,
      ((koszulSign k (insert i (t.erase k)) : ℤ) : B) * f k *
        c (insert i (t.erase k)) = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hik : i ≠ k := fun h ↦ hit (h ▸ hk)
  have hiek : i ∉ t.erase k := fun h ↦ hit (Finset.mem_erase.1 h).2
  rw [congrArg (koszulSign i) (Finset.insert_erase hk).symm]
  have hcast : ((koszulSign i (insert k (t.erase k)) : ℤ) : B) *
      ((koszulSign k (insert i (t.erase k)) : ℤ) : B) =
      -(((koszulSign i (t.erase k) : ℤ) : B) *
        ((koszulSign k (t.erase k) : ℤ) : B)) := by
    rw [← Int.cast_mul, koszulSign_insert_mul_koszulSign_insert hik hiek
      (Finset.notMem_erase k t), Int.cast_neg, Int.cast_mul]
  linear_combination (f k * c (insert i (t.erase k))) * hcast

/-- If `fᵢ = 1`, then `d h + h d` is the identity for the contraction `h` with the `i`-th
coordinate. -/
theorem koszulDiffFun_koszulHtpyFun (f : Fin m → B) {i : Fin m} (hfi : f i = 1)
    (c : Finset (Fin m) → B) (t : Finset (Fin m)) :
    koszulDiffFun f (koszulHtpyFun i c) t + koszulHtpyFun i (koszulDiffFun f c) t = c t := by
  classical
  by_cases hit : i ∈ t
  · rw [koszulHtpyFun, ite_eq_left hit, add_zero, koszulDiffFun,
      Finset.sum_eq_single_of_mem i hit ?_]
    · rw [koszulHtpyFun, ite_eq_right (Finset.notMem_erase i t), Finset.insert_erase hit, hfi,
        mul_one, ← mul_assoc, cast_koszulSign_mul_self, one_mul]
    · intro k hk hki
      rw [koszulHtpyFun, ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm hki, hit⟩), mul_zero]
  · have hiek : ∀ k ∈ t, i ∉ t.erase k := fun k _ h ↦ hit (Finset.mem_erase.1 h).2
    have hik : ∀ k ∈ t, i ≠ k := fun k hk h ↦ hit (h ▸ hk)
    have hA : koszulDiffFun f (koszulHtpyFun i c) t =
        ∑ k ∈ t, ((koszulSign k (t.erase k) : ℤ) : B) * f k *
          (((koszulSign i (t.erase k) : ℤ) : B) * c (insert i (t.erase k))) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [koszulHtpyFun, ite_eq_right (hiek k hk)]
    have hB : koszulDiffFun f c (insert i t) = ((koszulSign i t : ℤ) : B) * c t +
        ∑ k ∈ t, ((koszulSign k (insert i (t.erase k)) : ℤ) : B) * f k *
          c (insert i (t.erase k)) := by
      rw [koszulDiffFun, Finset.sum_insert hit, Finset.erase_insert hit, hfi, mul_one]
      refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [Finset.erase_insert_of_ne (hik k hk)]
    rw [koszulHtpyFun, ite_eq_right hit, hA, hB]
    linear_combination sum_koszulSign_erase_add_eq_zero f c hit +
      c t * cast_koszulSign_mul_self (B := B) i t

/-- If some `fᵢ` is `1`, then every element of the kernel of the Koszul differential is a boundary.
-/
theorem exists_sum_koszulRatioCoeff_eq (f : Fin m → B) {i : Fin m} (hfi : f i = 1) (j : ℤ)
    (c : koszulIndex m (j + 1) → B)
    (hc : ∀ u : koszulIndex m (j + 1 + 1),
      ∑ t : koszulIndex m (j + 1), koszulRatioCoeff f t u * c t = 0) :
    ∃ v : koszulIndex m j → B,
      ∀ t : koszulIndex m (j + 1), ∑ s : koszulIndex m j, koszulRatioCoeff f s t * v s = c t := by
  classical
  have hC : ∀ u : Finset (Fin m), koszulDiffFun f (koszulExtend c) u = 0 := by
    intro u
    by_cases hu : (u.card : ℤ) = j + 1 + 1
    · exact (sum_koszulRatioCoeff_mul f c ⟨u, hu⟩).symm.trans (hc ⟨u, hu⟩)
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : (((u.erase k).card : ℕ) : ℤ) ≠ j + 1 := by
        rw [Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.card_pos.2 ⟨k, hk⟩), Nat.cast_one]
        lia
      rw [koszulExtend_of_ne c hne, mul_zero]
  refine ⟨fun s ↦ koszulHtpyFun i (koszulExtend c) s.1, fun t ↦ ?_⟩
  rw [sum_koszulRatioCoeff_mul]
  refine Eq.trans (koszulDiffFun_congr f (c' := koszulHtpyFun i (koszulExtend c)) t.1
    fun k hk ↦ ?_) ?_
  · exact koszulExtend_apply (fun s : koszulIndex m j ↦ koszulHtpyFun i (koszulExtend c) s.1)
      (koszulErase t hk)
  · have hH : koszulHtpyFun i (koszulDiffFun f (koszulExtend c)) t.1 = 0 := by
      by_cases hit : i ∈ t.1
      · rw [koszulHtpyFun, ite_eq_left hit]
      · rw [koszulHtpyFun, ite_eq_right hit, hC, mul_zero]
    have key := koszulDiffFun_koszulHtpyFun f hfi (koszulExtend c) t.1
    rw [hH, add_zero] at key
    exact key.trans (koszulExtend_apply c t)

end DCAG.AlgebraicGeometry.ProjKoszulComplex
