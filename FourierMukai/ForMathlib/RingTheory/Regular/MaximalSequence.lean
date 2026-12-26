/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Maximal regular sequences which are part of a minimal set of generators

Let `I` be an ideal of a Noetherian local ring $(Q,\mathfrak m)$ with $I\subseteq\mathfrak m$.  By
prime avoidance there is a maximal regular sequence in `I` which is part of a minimal set of
generators of `I`.

## Main results

* `RingTheory.Sequence.exists_isRegular_forall_notMem_nonZeroDivisors`: the statement above.

## References

* [Gul71] T. H. Gulliksen, *A homological characterization of local complete intersections*.

## Tags

regular sequence, prime avoidance, minimal generators
-/

public section

open IsLocalRing

namespace RingTheory.Sequence

variable {Q : Type*} [CommRing Q] [IsLocalRing Q]

/-- By Nakayama's lemma, an ideal with a nonzerodivisor modulo `J` is not contained in
$J+\mathfrak mI$. -/
private theorem not_le_sup_maximalIdeal_mul [IsNoetherianRing Q] {I J : Ideal Q}
    [Nontrivial (Q ⧸ J)] {x : Q} (hx : x ∈ I)
    (hxJ : Ideal.Quotient.mk J x ∈ nonZeroDivisors (Q ⧸ J)) : ¬ I ≤ J ⊔ maximalIdeal Q * I :=
  fun h ↦ by
    have h' : I ≤ J := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I)
      (maximalIdeal_le_jacobson _) h
    exact nonZeroDivisors.ne_zero hxJ (Ideal.Quotient.eq_zero_iff_mem.2 (h' hx))

/-- Let $J\subseteq I\subseteq\mathfrak m$ be ideals of a Noetherian local ring.  If `I` contains a
nonzerodivisor modulo `J`, it contains one outside $J+\mathfrak mI$. -/
theorem exists_mem_nonZeroDivisors_notMem_sup_mul [IsNoetherianRing Q] {I J : Ideal Q}
    (hI : I ≤ maximalIdeal Q) (hJ : J ≤ I) {x : Q} (hx : x ∈ I)
    (hxJ : Ideal.Quotient.mk J x ∈ nonZeroDivisors (Q ⧸ J)) :
    ∃ y ∈ I, Ideal.Quotient.mk J y ∈ nonZeroDivisors (Q ⧸ J) ∧ y ∉ J ⊔ maximalIdeal Q * I := by
  classical
  have : Nontrivial (Q ⧸ J) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal Q).ne_top (hJ.trans hI))
  let s := (associatedPrimes.finite (Q ⧸ J) (Q ⧸ J)).toFinset
  let g : Option (Ideal (Q ⧸ J)) → Ideal Q
    | none => J ⊔ maximalIdeal Q * I
    | some p => p.comap (Ideal.Quotient.mk J)
  have hav : ¬ (I : Set Q) ⊆ ⋃ i ∈ (↑(insert none (s.image some)) : Set (Option _)), g i := by
    rw [Ideal.subset_union_prime none none]
    · rintro ⟨i, hi, hIi⟩
      rcases i with _ | p
      · exact not_le_sup_maximalIdeal_mul hx hxJ hIi
      · have hp : p ∈ associatedPrimes (Q ⧸ J) (Q ⧸ J) := by simpa [s] using hi
        have := Set.mem_biUnion (t := fun p : Ideal (Q ⧸ J) ↦ (p : Set (Q ⧸ J))) hp (hIi hx)
        rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at this
        exact this hxJ
    · intro i hi hne _
      rcases i with _ | p
      · exact absurd rfl hne
      · have hp : p ∈ associatedPrimes (Q ⧸ J) (Q ⧸ J) := by simpa [s] using hi
        have := hp.isPrime
        exact Ideal.comap_isPrime _ p
  obtain ⟨y, hy, hyn⟩ := Set.not_subset.1 hav
  refine ⟨y, hy, ?_, fun h ↦ hyn (Set.mem_biUnion (x := none) (by simp) h)⟩
  by_contra hy'
  rw [← SetLike.mem_coe, ← Set.mem_compl_iff,
    ← biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hy'
  obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hy'
  exact hyn (Set.mem_biUnion (x := some p) (by simpa [s] using hp) hyp)

/-- A regular sequence in the maximal ideal stays regular when an element of the maximal ideal is
appended which is a nonzerodivisor modulo the sequence. -/
theorem IsRegular.append_singleton {rs : List Q} (hrs : IsRegular Q rs) {y : Q}
    (hy : y ∈ maximalIdeal Q)
    (hyn : Ideal.Quotient.mk (Ideal.ofList rs) y ∈ nonZeroDivisors (Q ⧸ Ideal.ofList rs)) :
    IsRegular Q (rs ++ [y]) := by
  have hrsm (r) (hr : r ∈ rs) : r ∈ maximalIdeal Q := by
    refine le_maximalIdeal (fun h ↦ hrs.top_ne_smul ?_) (Ideal.subset_span (s := {r | r ∈ rs}) hr)
    rw [show Ideal.span {r | r ∈ rs} = Ideal.ofList rs from rfl] at h
    rw [h, Submodule.top_smul]
  refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _
    (fun r hr ↦ (List.mem_append.1 hr).elim (hrsm r) fun h ↦ List.mem_singleton.1 h ▸ hy) ?_
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  refine ⟨hrs.toIsWeaklyRegular, fun z hz ↦ ?_⟩
  rw [smul_eq_mul, Ideal.mul_top] at hz ⊢
  rw [smul_eq_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_mul] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((mem_nonZeroDivisors_iff.1 hyn).1 _ hz)

private theorem mem_maximalIdeal_of_add_mul_mem {J K : Ideal Q} {s a y : Q} (hs : s ∈ J)
    (h : s + a * y ∈ K) (hy : y ∉ J ⊔ K) : a ∈ maximalIdeal Q := by
  by_contra hu
  obtain ⟨u, rfl⟩ := not_not.1 hu
  have h' : u * y ∈ J ⊔ K := by
    rw [← add_sub_cancel_left s (u * y)]
    exact Ideal.sub_mem _ (Ideal.mem_sup_right h) (Ideal.mem_sup_left hs)
  exact hy (by simpa using Ideal.mul_mem_left _ (↑u⁻¹ : Q) h')

/-- Let $I\subseteq\mathfrak m$ be an ideal of a Noetherian local ring $(Q,\mathfrak m,k)$.  There
is a regular sequence $f_1,\dots,f_c$ in `I`, part of a minimal set of generators of `I` (its
classes in $I/\mathfrak mI$ are linearly independent over `k`), such that every element of `I` is a
zero-divisor modulo $(f_1,\dots,f_c)$.

This is the choice of the sequence $a_1,\dots,a_c$ in the proof of the theorem of [Gul71]: "Let
$a_1,\dots,a_c$ be a maximal $\tilde R$-sequence in $\mathfrak A$ […]. This sequence can be chosen
such that it can be extended to a minimal set of generators for $\mathfrak A$." -/
theorem exists_isRegular_forall_notMem_nonZeroDivisors [IsNoetherianRing Q] (I : Ideal Q)
    (hI : I ≤ maximalIdeal Q) :
    ∃ (c : ℕ) (f : Fin c → Q), IsRegular Q (List.ofFn f) ∧ Ideal.span (Set.range f) ≤ I ∧
      (∀ r : Fin c → Q, ∑ j, r j * f j ∈ maximalIdeal Q * I → ∀ j, r j ∈ maximalIdeal Q) ∧
      ∀ x ∈ I, Ideal.Quotient.mk (Ideal.span (Set.range f)) x ∉
        nonZeroDivisors (Q ⧸ Ideal.span (Set.range f)) := by
  let P (J : Ideal Q) : Prop := ∃ (c : ℕ) (f : Fin c → Q), Ideal.span (Set.range f) = J ∧
    IsRegular Q (List.ofFn f) ∧ J ≤ I ∧
      ∀ r : Fin c → Q, ∑ j, r j * f j ∈ maximalIdeal Q * I → ∀ j, r j ∈ maximalIdeal Q
  have hP : {J | P J}.Nonempty :=
    ⟨⊥, 0, Fin.elim0, by simp, by simpa using IsRegular.nil Q Q, bot_le, fun _ _ j ↦ j.elim0⟩
  obtain ⟨_, ⟨c, f, rfl, hf, hfI, hind⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 ‹_› _ hP
  refine ⟨c, f, hf, hfI, hind, fun x hx hxn ↦ ?_⟩
  obtain ⟨y, hyI, hyn, hy⟩ := exists_mem_nonZeroDivisors_notMem_sup_mul hI hfI hx hxn
  have hlist : Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
    congrArg Ideal.span (Set.ext fun _ ↦ List.mem_ofFn)
  have hrange : Ideal.span (Set.range (Fin.snoc f y : Fin (c + 1) → Q)) =
      Ideal.span (Set.range f) ⊔ Ideal.span {y} := by
    rw [Fin.range_snoc, Set.insert_eq, Ideal.span_union, sup_comm]
  refine hmax (Ideal.span (Set.range (Fin.snoc f y : Fin (c + 1) → Q)))
    ⟨c + 1, Fin.snoc f y, rfl, ?_, ?_, fun r hr ↦ ?_⟩ ?_
  · have := hf.append_singleton (hI hyI) (by rwa [hlist])
    rw [List.ofFn_succ', List.concat_eq_append]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
  · exact hrange ▸ sup_le hfI ((Ideal.span_singleton_le_iff_mem I).2 hyI)
  · rw [Fin.sum_univ_castSucc] at hr
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hr
    have hlast : r (Fin.last c) ∈ maximalIdeal Q := mem_maximalIdeal_of_add_mul_mem
      (J := Ideal.span (Set.range f)) (Submodule.sum_mem _ fun j _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)) hr hy
    refine Fin.lastCases hlast fun j ↦ hind (fun j ↦ r j.castSucc) ?_ j
    rw [← add_sub_cancel_right (∑ j, r j.castSucc * f j) (r (Fin.last c) * y)]
    exact Ideal.sub_mem _ hr (Ideal.mul_mem_mul hlast hyI)
  · refine lt_of_le_of_ne (hrange ▸ le_sup_left) fun h ↦ hy (Ideal.mem_sup_left ?_)
    exact h ▸ Ideal.subset_span ⟨Fin.last c, Fin.snoc_last _ _⟩

end RingTheory.Sequence
