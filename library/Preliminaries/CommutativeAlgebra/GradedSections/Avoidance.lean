/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSections/Avoidance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Graded prime avoidance

Let `I` be a homogeneous ideal of an `ℕ`-graded ring with `I ⊆ S₊`.

## Main results

* `DCAG.GradedAvoidance.exists_homogeneous_pos_notMem`: if `I ⊄ P` for an ideal `P`, then `I` has a
  homogeneous element of positive degree outside `P`.
* `DCAG.GradedAvoidance.exists_homogeneous_pos_forall_notMem`: the same for finitely many
  homogeneous primes at once.

## References

* [Stacks Project, Tag 00JS](https://stacks.math.columbia.edu/tag/00JS)
* [Stacks Project, Tag 00DS](https://stacks.math.columbia.edu/tag/00DS) — the ungraded
  statement, which Mathlib has as `Ideal.subset_union_prime`.
-/

@[expose] public section

open DirectSum

namespace DCAG.GradedAvoidance

variable {ι : Type*} {σ : Type*} {A : Type*} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A homogeneous ideal inside the irrelevant ideal has no nonzero element of degree zero. -/
theorem eq_zero_of_mem_graded_zero {I : Ideal A}
    (hI : I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) {x : A} (hx : x ∈ 𝒜 0)
    (hxI : x ∈ I) : x = 0 := by
  have := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 x).mp (hI hxI)
  rwa [GradedRing.proj_apply, decompose_of_mem_same 𝒜 hx] at this

/-- Let `I ⊆ S₊` be a homogeneous ideal and `P` an ideal with `I ⊄ P`. Then `I` has a homogeneous
element of positive degree outside `P`. -/
theorem exists_homogeneous_pos_notMem {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (hIrr : I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) {P : Ideal A}
    (hne : ¬ I ≤ P) : ∃ (d : ℕ) (x : A), 0 < d ∧ x ∈ 𝒜 d ∧ x ∈ I ∧ x ∉ P := by
  classical
  obtain ⟨f, hfI, hfP⟩ := Set.not_subset.mp hne
  -- some homogeneous component of `f` is outside `P`
  by_contra hcon
  refine hfP ?_
  rw [← sum_support_decompose 𝒜 f]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  by_cases hd : d = 0
  · subst hd
    rw [eq_zero_of_mem_graded_zero 𝒜 hIrr (decompose 𝒜 f 0).2 (hI 0 hfI)]
    exact P.zero_mem
  · by_contra hmem
    exact hcon ⟨d, (decompose 𝒜 f d : A), Nat.pos_of_ne_zero hd, (decompose 𝒜 f d).2,
      hI d hfI, hmem⟩

/-- A finite product of homogeneous ideals is homogeneous. -/
theorem isHomogeneous_prod (s : Finset ι) (𝔭 : ι → Ideal A)
    (h : ∀ i ∈ s, (𝔭 i).IsHomogeneous 𝒜) : (∏ i ∈ s, 𝔭 i).IsHomogeneous 𝒜 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Ideal.IsHomogeneous.top 𝒜
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A factor of a finite product of ideals contains it. -/
theorem prod_le_of_mem {s : Finset ι} (𝔭 : ι → Ideal A) {j : ι} (hj : j ∈ s) :
    ∏ i ∈ s, 𝔭 i ≤ 𝔭 j := by
  classical
  rw [← Finset.prod_erase_mul _ _ hj]
  exact Ideal.mul_le_inf.trans inf_le_right

/-- In a prime ideal `P`, if `a ∈ P` and `a ^ m + b ^ n ∈ P` with `0 < m`, `0 < n`, then `b ∈ P`. -/
private theorem mem_of_mem_of_add_pow_mem {P : Ideal A} (hP : P.IsPrime) {a b : A} {m n : ℕ}
    (ha : a ∈ P) (hm : 0 < m) (hn : 0 < n) (h : a ^ m + b ^ n ∈ P) : b ∈ P :=
  (hP.pow_mem_iff_mem n hn).mp (by simpa using Ideal.sub_mem _ h (Ideal.pow_mem_of_mem _ ha _ hm))

/-- Let `x` be a homogeneous element of positive degree in the homogeneous ideal `I ⊆ S₊` that lies
in the prime `P` but in none of the homogeneous primes `𝔭 i`, where `I ⊄ P` and no `𝔭 i` is
contained in `P`. Then some homogeneous element of positive degree in `I` lies neither in `P` nor in
any `𝔭 i`: a sum `x ^ e + y ^ d` with `y ∈ I * ∏ 𝔭 i`. -/
private theorem exists_homogeneous_pos_notMem_of_mem {𝔭 : ι → Ideal A} {s : Finset ι}
    (hhom : ∀ i ∈ s, (𝔭 i).IsHomogeneous 𝒜) (hprime : ∀ i ∈ s, (𝔭 i).IsPrime) {I : Ideal A}
    (hI : I.IsHomogeneous 𝒜) (hIrr : I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) {P : Ideal A}
    (hP : P.IsPrime) (hIP : ¬ I ≤ P) (hs : ∀ i ∈ s, ¬ 𝔭 i ≤ P) {d : ℕ} {x : A} (hd : 0 < d)
    (hxd : x ∈ 𝒜 d) (hxI : x ∈ I) (hxP : x ∈ P) (hx : ∀ i ∈ s, x ∉ 𝔭 i) :
    ∃ (d : ℕ) (x : A), 0 < d ∧ x ∈ 𝒜 d ∧ x ∈ I ∧ x ∉ P ∧ ∀ i ∈ s, x ∉ 𝔭 i := by
  have hJr : ¬ (∏ i ∈ s, 𝔭 i) * I ≤ P := fun hle ↦ (hP.mul_le.mp hle).elim
    (fun h ↦ let ⟨i, hi, hile⟩ := hP.prod_le.mp h; hs i hi hile) hIP
  obtain ⟨e, y, he, hye, hyJ, hyP⟩ := exists_homogeneous_pos_notMem 𝒜
    ((isHomogeneous_prod 𝒜 _ 𝔭 hhom).mul hI) (Ideal.mul_le_right.trans hIrr) hJr
  refine ⟨d * e, x ^ e + y ^ d, Nat.mul_pos hd he, add_mem ?_ ?_, add_mem ?_ ?_,
    fun h ↦ hyP (mem_of_mem_of_add_pow_mem hP hxP he hd h), fun i hi h ↦ hx i hi ?_⟩
  · simpa [Nat.mul_comm, smul_eq_mul] using SetLike.pow_mem_graded e hxd
  · simpa [smul_eq_mul] using SetLike.pow_mem_graded d hye
  · exact Ideal.pow_mem_of_mem _ hxI _ he
  · exact Ideal.pow_mem_of_mem _ (Ideal.mul_le_right hyJ) _ hd
  · have hy : y ∈ 𝔭 i := prod_le_of_mem 𝔭 hi (Ideal.mul_le_inf.trans inf_le_left hyJ)
    exact mem_of_mem_of_add_pow_mem (hprime i hi) hy hd he (by rwa [add_comm] at h)

/-- Let `I ⊆ S₊` be a homogeneous ideal that is contained in none of finitely many homogeneous
primes. Then `I` has a homogeneous element of positive degree outside all of them. -/
theorem exists_homogeneous_pos_forall_notMem (𝔭 : ι → Ideal A) :
    ∀ (s : Finset ι), (∀ i ∈ s, (𝔭 i).IsHomogeneous 𝒜) → (∀ i ∈ s, (𝔭 i).IsPrime) →
      ∀ (I : Ideal A), I.IsHomogeneous 𝒜 → I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal →
        (∀ i ∈ s, ¬ I ≤ 𝔭 i) →
        ∃ (d : ℕ) (x : A), 0 < d ∧ x ∈ 𝒜 d ∧ x ∈ I ∧ ∀ i ∈ s, x ∉ 𝔭 i := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro hhom hprime I hI hIrr hne
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨1, 0, Nat.one_pos, zero_mem _, I.zero_mem, by simp⟩
    -- choose `r` with `𝔭 r` minimal among the family
    obtain ⟨r, hrs, hrmin⟩ := Finset.exists_minimalFor 𝔭 s hs
    have hsub : s.erase r ⊂ s := Finset.erase_ssubset hrs
    have hmem' : ∀ i ∈ s.erase r, i ∈ s := fun i hi ↦ Finset.mem_of_mem_erase hi
    obtain ⟨d, x, hd, hxd, hxI, hx⟩ := ih _ hsub (fun i hi ↦ hhom i (hmem' i hi))
      (fun i hi ↦ hprime i (hmem' i hi)) I hI hIrr (fun i hi ↦ hne i (hmem' i hi))
    have hall {z : A} (hz : z ∉ 𝔭 r) (hz' : ∀ i ∈ s.erase r, z ∉ 𝔭 i) (i) (hi : i ∈ s) :
        z ∉ 𝔭 i := by
      by_cases hir : i = r
      · exact hir ▸ hz
      · exact hz' i (Finset.mem_erase.mpr ⟨hir, hi⟩)
    by_cases hxr : x ∈ 𝔭 r
    · obtain ⟨d', x', hd', hxd', hxI', hxr', hx'⟩ := exists_homogeneous_pos_notMem_of_mem 𝒜
        (fun i hi ↦ hhom i (hmem' i hi)) (fun i hi ↦ hprime i (hmem' i hi)) hI hIrr (hprime r hrs)
        (hne r hrs) (fun i hi hle ↦ hx i hi (hrmin (hmem' i hi) hle hxr)) hd hxd hxI hxr hx
      exact ⟨d', x', hd', hxd', hxI', hall hxr' hx'⟩
    · exact ⟨d, x, hd, hxd, hxI, hall hxr hx⟩

end DCAG.GradedAvoidance
