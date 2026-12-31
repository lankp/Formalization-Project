/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/FractionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Total rings of fractions

Let `R` be a ring with finitely many minimal primes `q₁, …, q_t` whose union is the set of the zero
divisors. Then the total ring of fractions of `R` is `R_{q₁} × ⋯ × R_{q_t}`.

## References

* [Stacks Project, Tag 02LX](https://stacks.math.columbia.edu/tag/02LX)
-/

@[expose] public section

/-- The set of the zero divisors of `R`. -/
def zeroDivisorsSet (R : Type*) [CommRing R] : Set R :=
  { x : R | x ∉ nonZeroDivisors R }

/-- An element `x` is a zero divisor if and only if `x * y = 0` for some `y ≠ 0`. -/
theorem mem_zeroDivisorsSet_iff {R : Type*} [CommRing R] (x : R) :
    x ∈ zeroDivisorsSet R ↔ ∃ y : R, y ≠ 0 ∧ x * y = 0 := by
  simp [zeroDivisorsSet, mem_nonZeroDivisors_iff_left, and_comm]

/-- An ideal contained in none of finitely many primes, whose union is the set of zero divisors,
contains a nonzerodivisor. -/
private theorem exists_mem_nonZeroDivisors_of_forall_not_le {R ι : Type*} [CommRing R] [Finite ι]
    {q : ι → Ideal R} (hq : ∀ i, (q i).IsPrime)
    (hzd : zeroDivisorsSet R = ⋃ i, (q i : Set R))
    {J : Ideal R} (hJ : ∀ i, ¬ J ≤ q i) : ∃ w ∈ J, w ∈ nonZeroDivisors R := by
  by_contra h
  push Not at h
  have hsub : (J : Set R) ⊆ ⋃ i ∈ Set.univ, (q i : Set R) := by
    simpa [← hzd, Set.subset_def, zeroDivisorsSet] using h
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · simpa using hsub J.zero_mem
  · obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime_finite Set.finite_univ i i
      fun i _ _ _ ↦ hq i).1 hsub
    exact hJ i hi

/-- Let `q` be a finite family of minimal primes and `i` an index with `q k ≠ q i` for `k ≠ i`. Then
there is `g ∉ q i` that maps to `0` in the localization at `q k` for every `k ≠ i`. -/
private theorem exists_notMem_forall_algebraMap_eq_zero {R ι : Type*} [CommRing R] [Finite ι]
    (q : ι → Ideal R) [∀ i, (q i).IsPrime] (hmin : ∀ i, q i ∈ minimalPrimes R) (i : ι)
    (hne : ∀ k ≠ i, q k ≠ q i) :
    ∃ g ∉ q i, ∀ k ≠ i, algebraMap R (Localization.AtPrime (q k)) g = 0 := by
  classical
  cases nonempty_fintype ι
  by_contra h
  push Not at h
  have hle : (Finset.univ.erase i).inf (fun k ↦ RingHom.ker (algebraMap R
      (Localization.AtPrime (q k)))) ≤ q i := fun g hg ↦ by
    by_contra hgi
    obtain ⟨k, hk, hgk⟩ := h g hgi
    exact hgk ((Submodule.mem_finsetInf.1 hg) k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩))
  obtain ⟨k, hk, hki⟩ := (Ideal.IsPrime.inf_le' inferInstance).1 hle
  -- `q i` is minimal over the kernel of `R → R_{q k}`, hence contracted from `R_{q k}`
  obtain ⟨p, hp, -, hpi⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (I := ⊥)
    (algebraMap R (Localization.AtPrime (q k))) (q i)
    ⟨⟨inferInstance, hki⟩, fun J hJ hJi ↦ (hmin i).2 ⟨hJ.1, bot_le⟩ hJi⟩
  have hik : q i ≤ q k := hpi ▸ (Ideal.comap_mono (IsLocalRing.le_maximalIdeal hp.ne_top)).trans
    (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime (q k)) (q k)).le
  exact hne k (Finset.ne_of_mem_erase hk) (((hmin k).2 ⟨inferInstance, bot_le⟩ hik).antisymm hik)

/-- Let `q₁, …, q_t` be distinct minimal primes of `R` whose union is the set of the zerodivisors of
`R`. Then the total ring of fractions of `R` is isomorphic to `R_{q₁} × ⋯ × R_{q_t}` as an
`R`-algebra. -/
@[stacks 02LX, ega "II 6.4.7" "partial"]
theorem nonempty_fractionRing_ringEquiv_pi_localization_atPrime
    {R : Type*} [CommRing R] (t : ℕ) (q : Fin t → Ideal R)
    (hmin : ∀ i, q i ∈ minimalPrimes R)
    (hinj : Function.Injective q)
    (hzd : zeroDivisorsSet R = ⋃ i, (q i : Set R)) :
    haveI : ∀ i, (q i).IsPrime := fun i ↦ (hmin i).isPrime
    Nonempty (FractionRing R ≃ₐ[R] (∀ i, Localization.AtPrime (q i))) := by
  have hq (i) : (q i).IsPrime := (hmin i).isPrime
  have : IsLocalization (nonZeroDivisors R) (∀ i, Localization.AtPrime (q i)) := by
    refine ⟨fun y ↦ Pi.isUnit_iff.2 fun i ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · refine IsLocalization.map_units (Localization.AtPrime (q i))
        (⟨y, fun hy ↦ ?_⟩ : (q i).primeCompl)
      exact (hzd ▸ Set.mem_iUnion_of_mem i hy : (y : R) ∈ zeroDivisorsSet R) y.2
    · -- the ideal of the `r` with `r z` in the image of `R` is contained in none of the `q i`
      let J : Ideal R := (LinearMap.range (Algebra.linearMap R _)).comap
        (LinearMap.toSpanSingleton R (∀ i, Localization.AtPrime (q i)) z)
      obtain ⟨w, ⟨a, ha⟩, hw⟩ := exists_mem_nonZeroDivisors_of_forall_not_le hq hzd (J := J)
        fun i hi ↦ by
          obtain ⟨g, hg, hg0⟩ := exists_notMem_forall_algebraMap_eq_zero q hmin i
            fun k hk h ↦ hk (hinj h)
          obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (q i).primeCompl (z i)
          refine ((hq i).mul_mem_iff_mem_or_mem.1 (hi (x := g * s) ⟨g * a, funext fun k ↦ ?_⟩)).elim
            hg s.2
          by_cases hk : k = i
          · subst hk
            simp [Algebra.smul_def, ← has, mul_left_comm, mul_comm]
          · simp [Algebra.smul_def, hg0 k hk]
      exact ⟨⟨a, w, hw⟩, by simpa [Algebra.smul_def, mul_comm] using ha.symm⟩
    · obtain ⟨w, hw, hw'⟩ := exists_mem_nonZeroDivisors_of_forall_not_le hq hzd
        (J := (Ideal.span {x - y}).annihilator) fun i hi ↦ by
          obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (q i).primeCompl _).1 (congrFun hxy i)
          exact c.2 (hi (by simpa [Submodule.mem_annihilator_span_singleton, mul_sub, sub_eq_zero]))
      refine ⟨⟨w, hw'⟩, ?_⟩
      simpa [Submodule.mem_annihilator_span_singleton, mul_sub, sub_eq_zero] using hw
  exact ⟨IsLocalization.algEquiv (nonZeroDivisors R) _ _⟩
