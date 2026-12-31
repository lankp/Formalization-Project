/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegrallyClosed/ProductOfDomains.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.RingTheory.Localization.Pi
public import Preliminaries.CommutativeAlgebra.IntegralClosure.Basic
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.CommutativeAlgebra.Localization.FractionRing

/-!
# Normal rings as products of normal domains

## Main results

* `isIntegrallyClosed_tfae_of_finite_minimalPrimes`: a reduced ring with finitely many minimal
  primes is normal if and only if it is integrally closed in its total ring of fractions, if and
  only if it is a finite product of normal domains.
* `nonZeroDivisors_pi`, `isFractionRing_pi`: nonzerodivisors and total rings of fractions of
  products.
* `isIntegrallyClosed_pi_iff`: a finite product is integrally closed if and only if each factor is.

## Implementation notes

The factors in the third condition lie in the universe of `R`. A fourth condition is added: the
product is that of the quotients by the minimal primes.

## References

* [StacksProject 030C](https://stacks.math.columbia.edu/tag/030C)
-/

@[expose] public section

universe u

/-! ### Total rings of fractions of products -/

/-- An element of a product is a nonzerodivisor if and only if each component is. -/
theorem nonZeroDivisors_pi {ι : Type*} {A : ι → Type*} [∀ i, MonoidWithZero (A i)] :
    nonZeroDivisors (∀ i, A i) = Submonoid.pi Set.univ fun i ↦ nonZeroDivisors (A i) := by
  classical
  ext x
  simp only [Submonoid.mem_pi, Set.mem_univ, forall_const, mem_nonZeroDivisors_iff]
  refine ⟨fun h i ↦ ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, fun h ↦
    ⟨fun z hz ↦ funext fun i ↦ (h i).1 (z i) (congrFun hz i),
      fun z hz ↦ funext fun i ↦ (h i).2 (z i) (congrFun hz i)⟩⟩
  · have hs : x * Pi.single i c = 0 := by rw [← Pi.single_mul_right, hc, Pi.single_zero]
    simpa using congrFun (h.1 _ hs) i
  · have hs : Pi.single i c * x = 0 := by rw [← Pi.single_mul_left, hc, Pi.single_zero]
    simpa using congrFun (h.2 _ hs) i

/-- A product of total rings of fractions is a total ring of fractions of the product. -/
instance isFractionRing_pi {ι : Type*} {A K : ι → Type*}
    [∀ i, CommSemiring (A i)] [∀ i, CommSemiring (K i)]
    [∀ i, Algebra (A i) (K i)] [∀ i, IsFractionRing (A i) (K i)] :
    IsFractionRing (∀ i, A i) (∀ i, K i) := by
  rw [IsFractionRing, nonZeroDivisors_pi]
  infer_instance

/-- A finite product of rings is integrally closed in its total ring of fractions if and only if
each factor is. -/
theorem isIntegrallyClosed_pi_iff {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] :
    IsIntegrallyClosed (∀ i, A i) ↔ ∀ i, IsIntegrallyClosed (A i) := by
  rw [isIntegrallyClosed_iff_isIntegrallyClosedIn (∀ i, FractionRing (A i))]
  exact IsIntegralClosure.pi_iff

/-! ### Comaximality of the minimal primes -/

/-- An element of `R` that vanishes in `R_𝔭` lies in `𝔭`. -/
private theorem mem_of_algebraMap_atPrime_eq_zero {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] {r : R} (h : algebraMap R (Localization.AtPrime p) r = 0) : r ∈ p := by
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p r).mp h
  exact mem_prime_of_smul_eq_zero R p r s (Ideal.mem_primeCompl_iff.mp s.2) hs

/-- If `R` is integrally closed in a product of localizations at primes `q k`, then the primes with
different indices are comaximal. -/
private theorem isCoprime_of_isIntegrallyClosedIn_pi {R : Type*} [CommRing R] {ι : Type*}
    (q : ι → Ideal R) [∀ i, (q i).IsPrime]
    [IsIntegrallyClosedIn R (∀ k, Localization.AtPrime (q k))] {i j : ι} (hij : i ≠ j) :
    IsCoprime (q i) (q j) := by
  classical
  set e : ∀ k, Localization.AtPrime (q k) := Pi.single i 1
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [e]
    · simp [e, Pi.single_eq_of_ne hk]
  have hint : IsIntegral R e := IsIdempotentElem.isIntegral he
  obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
  have hcomp : ∀ k, algebraMap R (Localization.AtPrime (q k)) r
      = e k := fun k ↦ congrFun hr k
  refine Ideal.isCoprime_iff_exists.mpr ⟨1 - r, ?_, r, ?_, by ring⟩
  · exact mem_of_algebraMap_atPrime_eq_zero _ (by rw [map_sub, map_one, hcomp i]; simp [e])
  · exact mem_of_algebraMap_atPrime_eq_zero _
      (by rw [hcomp j]; simp [e, Pi.single_eq_of_ne (Ne.symm hij)])

/-- If `q` enumerates the minimal primes of a reduced ring `R` without repetition, then `∏ᵢ R_{qᵢ}`
is a total ring of fractions of `R`. -/
theorem isLocalization_pi_localization_atPrime {R : Type*} [CommRing R] [IsReduced R]
    {ι : Type*} [Finite ι] (q : ι → Ideal R) [∀ i, (q i).IsPrime]
    (hmem : ∀ i, q i ∈ minimalPrimes R) (hinj : Function.Injective q)
    (hsurj : ∀ p ∈ minimalPrimes R, ∃ i, q i = p) :
    IsLocalization (nonZeroDivisors R) (∀ i, Localization.AtPrime (q i)) := by
  set e := (Finite.equivFin ι).symm
  have hunion : (⋃ i, (q i : Set R)) = ⋃ p ∈ minimalPrimes R, (p : Set R) :=
    subset_antisymm (Set.iUnion_subset fun i ↦ Set.subset_biUnion_of_mem (hmem i))
      (Set.iUnion₂_subset fun p hp ↦ by
        obtain ⟨i, rfl⟩ := hsurj p hp
        exact Set.subset_iUnion (fun i ↦ (q i : Set R)) i)
  -- `zeroDivisorsSet` (the complement of `nonZeroDivisors`) and `zeroDivisorSet` (an existential)
  -- are two spellings of the same set; `mem_zeroDivisorsSet_iff` identifies them.
  have hsets : zeroDivisorsSet R = zeroDivisorSet R :=
    Set.ext fun x ↦ (mem_zeroDivisorsSet_iff x).trans mem_zeroDivisorSet.symm
  have hzd : zeroDivisorsSet R = ⋃ k, (q (e k) : Set R) := by
    rw [hsets, e.surjective.iUnion_comp fun i ↦ (q i : Set R),
      ← iUnion_minimalPrimes_eq_zeroDivisors R, hunion]
  obtain ⟨f⟩ := nonempty_fractionRing_ringEquiv_pi_localization_atPrime (Nat.card ι)
    (fun k ↦ q (e k))
    (fun k ↦ hmem _) (hinj.comp e.injective) hzd
  have : IsLocalization (nonZeroDivisors R) (∀ k, Localization.AtPrime (q (e k))) :=
    IsLocalization.isLocalization_of_algEquiv _ f
  exact IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.piCongrLeft R (fun i ↦ Localization.AtPrime (q i)) e)

/-- Let `R` be reduced with finitely many minimal primes. If `R` is integrally closed in its total
ring of fractions, then its minimal primes are pairwise comaximal. -/
private theorem pairwise_isCoprime_minimalPrimes {R : Type u} [CommRing R] [IsReduced R]
    (hR : (minimalPrimes R).Finite) [IsIntegrallyClosed R] :
    Pairwise (Function.onFun IsCoprime fun p : minimalPrimes R ↦ (p : Ideal R)) := by
  have hfin : Finite (minimalPrimes R) := hR
  have hprime : ∀ p : minimalPrimes R, (p : Ideal R).IsPrime := fun p ↦ p.2.1.1
  have : IsLocalization (nonZeroDivisors R)
      (∀ p : minimalPrimes R, Localization.AtPrime (p : Ideal R)) :=
    isLocalization_pi_localization_atPrime _ (fun p ↦ p.2) Subtype.val_injective
      fun p hp ↦ ⟨⟨p, hp⟩, rfl⟩
  have : IsIntegrallyClosedIn R (∀ p : minimalPrimes R, Localization.AtPrime (p : Ideal R)) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn _).mp ‹IsIntegrallyClosed R›
  exact fun p p' hpp' ↦ isCoprime_of_isIntegrallyClosedIn_pi _ hpp'

/-- If the minimal primes of a reduced ring `R` are finitely many and pairwise comaximal, then
`R → ∏_𝔭 R/𝔭` is bijective. -/
private theorem bijective_pi_quotient_mk_minimalPrimes {R : Type u} [CommRing R] [IsReduced R]
    (hR : (minimalPrimes R).Finite)
    (hcop : Pairwise (Function.onFun IsCoprime fun p : minimalPrimes R ↦ (p : Ideal R))) :
    Function.Bijective
      (RingHom.pi fun p : minimalPrimes R ↦ Ideal.Quotient.mk (p : Ideal R)) := by
  have hfin : Finite (minimalPrimes R) := hR
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [eq_zero_iff_mem_all_minimalPrimes R]
    intro p hp
    simpa [RingHom.pi_apply, Ideal.Quotient.eq_zero_iff_mem] using congrFun hx ⟨p, hp⟩
  · obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop x
    exact ⟨r, funext hr⟩

/-! ### The theorem -/

/-- For a reduced ring `R` with finitely many minimal primes the following are equivalent: `R` is
normal; `R` is integrally closed in its total ring of fractions; `R` is a finite product of normal
domains; `R → ∏_𝔭 R/𝔭`, over the minimal primes, is bijective and each `R/𝔭` is integrally
closed. See also [EGA, IV 5.13.5], [EGA, IV 6.14.1.1]. -/
@[stacks 030C]
theorem isIntegrallyClosed_tfae_of_finite_minimalPrimes {R : Type u} [CommRing R]
    [IsReduced R] (hR : (minimalPrimes R).Finite) :
    List.TFAE
      [ ∀ (p : Ideal R) [p.IsPrime],
          IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p),
        IsIntegrallyClosed R,
        ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, CommRing (A i)),
          (∀ i, IsDomain (A i)) ∧ (∀ i, IsIntegrallyClosed (A i)) ∧
            Nonempty (R ≃+* ∀ i, A i),
        (∀ p ∈ minimalPrimes R, IsIntegrallyClosed (R ⧸ p)) ∧
          Function.Bijective
            (RingHom.pi fun p : minimalPrimes R ↦ Ideal.Quotient.mk (p : Ideal R)) ] := by
  have hfin : Finite (minimalPrimes R) := hR
  have hprime : ∀ p : minimalPrimes R, (p : Ideal R).IsPrime := fun p ↦ p.2.1.1
  tfae_have 1 → 2 := fun h ↦ (isNormalRing_iff.mpr h).isIntegrallyClosed
  tfae_have 2 → 4 := by
    intro h
    have hbij := bijective_pi_quotient_mk_minimalPrimes hR (pairwise_isCoprime_minimalPrimes hR)
    refine ⟨fun p hp ↦ ?_, hbij⟩
    have hic : IsIntegrallyClosed (∀ p : minimalPrimes R, R ⧸ (p : Ideal R)) :=
      IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ hbij)
    exact (isIntegrallyClosed_pi_iff _).mp hic ⟨p, hp⟩
  tfae_have 4 → 3 := by
    rintro ⟨h1, h2⟩
    set ε := Finite.equivFin (minimalPrimes R)
    refine ⟨Nat.card (minimalPrimes R), fun k ↦ R ⧸ ((ε.symm k : minimalPrimes R) : Ideal R),
      fun k ↦ inferInstance, fun k ↦ inferInstance, fun k ↦ h1 _ (ε.symm k).2, ⟨?_⟩⟩
    exact (RingEquiv.ofBijective _ h2).trans
      (RingEquiv.piCongrLeft (fun p : minimalPrimes R ↦ R ⧸ (p : Ideal R)) ε.symm).symm
  tfae_have 3 → 1 := by
    rintro ⟨n, A, hcr, hdom, hic, ⟨e⟩⟩
    have hn : ∀ k, IsNormalRing (A k) := by
      intro k p hp
      have : IsDomain (A k) := hdom k
      have : IsIntegrallyClosed (A k) := hic k
      exact ⟨inferInstance, isIntegrallyClosed_of_isLocalization (R := A k)
        (S := Localization.AtPrime p) p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
    exact IsNormalRing.congr (A := ∀ i, A i) e.symm (isNormalRing_pi hn)
  tfae_finish
