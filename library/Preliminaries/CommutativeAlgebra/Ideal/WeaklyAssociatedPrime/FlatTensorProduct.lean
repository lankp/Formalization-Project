/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/FlatTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import SchemeTheory.MoreOnFlatness.Flat.UniversallyInjectiveBaseChange

/-!
# Weakly associated primes of a tensor product with a flat module

Let `R → S` be a ring map, `N` an `S`-module flat over `R`, and `M` an `R`-module.

## Main results

* `isWeaklyAssociatedPrime_comap_tensorProduct`: a prime of `S` that is weakly associated to
  `N ⊗[R] M` lies over a prime of `R` that is weakly associated to `M`, if `M` has finitely many
  weakly associated primes.
* `isStrictlyAssociatedPrime_maximalIdeal_quotient_of_isWeaklyAssociatedPrime_tensorProduct`: let
  `R → S` be local and essentially of finite presentation, and `N` finitely presented. If the
  maximal ideal of `S` is weakly associated to `N ⊗[R] M`, then it is associated to `N ⧸ 𝔪N`.
* `finite_weaklyAssociatedPrimes_localizedModule`: finiteness of the set of weakly associated primes
  passes to localizations.
* `Module.Flat.exists_finset_tmul_of_smul_eq_zero`: an element of `N ⊗[R] M` that is annihilated by
  `r` is a finite sum of tensors `n ⊗ m` with `r • m = 0`.

## Implementation notes

The tensor product is written `N ⊗[R] M`, since Mathlib puts the `S`-module structure on the left
factor. "Associated" means: the annihilator of an element.

## References

* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
* [Stacks Project, Tag 05II](https://stacks.math.columbia.edu/tag/05II)
* [Stacks Project, Tag 0547](https://stacks.math.columbia.edu/tag/0547)
* [Stacks Project, Tag 0566](https://stacks.math.columbia.edu/tag/0566)
* [Stacks Project, Tag 05C9](https://stacks.math.columbia.edu/tag/05C9)
* [Stacks Project, Tag 05DE](https://stacks.math.columbia.edu/tag/05DE)
* [Stacks Project, Tag 05DF](https://stacks.math.columbia.edu/tag/05DF)
-/

@[expose] public section

open TensorProduct

universe u v w t

/-- An element of `N ⊗[R] M` annihilated by a scalar `r : R`, with `N` flat over `R`, is a
finite sum of tensors `n ⊗ₜ m` in which every right-hand factor is annihilated by `r`. -/
theorem Module.Flat.exists_finset_tmul_of_smul_eq_zero {R : Type u} [CommRing R]
    {N : Type w} [AddCommGroup N] [Module R N] [Module.Flat R N]
    {M : Type t} [AddCommGroup M] [Module R M] (r : R) (z : N ⊗[R] M) (hz : r • z = 0) :
    ∃ T : Finset (N × M), (∀ x ∈ T, r • x.2 = 0) ∧ z = ∑ x ∈ T, x.1 ⊗ₜ[R] x.2 := by
  classical
  set f : M →ₗ[R] M := LinearMap.lsmul R M r with hf
  have hex : Function.Exact (LinearMap.lTensor N (LinearMap.ker f).subtype)
      (LinearMap.lTensor N f) :=
    Module.Flat.lTensor_exact N (LinearMap.exact_subtype_ker_map f)
  have hzk : LinearMap.lTensor N f z = 0 := by
    have hlt : LinearMap.lTensor N f = LinearMap.lsmul R (N ⊗[R] M) r := by
      ext n m
      simp [hf, TensorProduct.tmul_smul]
    rw [hlt]
    simpa using hz
  obtain ⟨y, hy⟩ := (hex z).mp hzk
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset y
  have hinj : ∀ a ∈ T, ∀ b ∈ T, (a.1, (a.2 : M)) = (b.1, (b.2 : M)) → a = b := by
    rintro ⟨n₁, k₁⟩ - ⟨n₂, k₂⟩ - hab
    simp only [Prod.mk.injEq, Subtype.coe_inj] at hab
    simp [hab.1, hab.2]
  refine ⟨T.image fun x ↦ (x.1, (x.2 : M)), ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨n, k⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact LinearMap.mem_ker.mp k.2
  · rw [← hy, hT, map_sum, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun x _ ↦ by simp

namespace DCAG.WeaklyAssociatedPrimes

/-- The two spellings of the set of weakly associated primes — as a set of ideals and as a set
of points of the prime spectrum — are finite together. -/
theorem finite_weakAss_iff {R : Type u} [CommRing R] {M : Type t} [AddCommGroup M]
    [Module R M] : (weakAss R M).Finite ↔ (weaklyAssociatedPrimes R M).Finite := by
  refine ⟨fun h ↦ (h.image PrimeSpectrum.asIdeal).subset ?_, fun h ↦ ?_⟩
  · intro I hI
    exact ⟨⟨I, hI.isPrime R M⟩, hI, rfl⟩
  · exact h.preimage (f := PrimeSpectrum.asIdeal) fun _ _ _ _ he ↦ PrimeSpectrum.ext he

/-- Finiteness of the set of weakly associated primes passes to a localization:  if `M` has
finitely many weakly associated primes over `R`, then `T⁻¹M` has finitely many over `T⁻¹R`. -/
theorem finite_weaklyAssociatedPrimes_localizedModule {R : Type u} [CommRing R]
    {M : Type t} [AddCommGroup M] [Module R M] (T : Submonoid R)
    (h : (weaklyAssociatedPrimes R M).Finite) :
    (weaklyAssociatedPrimes (Localization T) (LocalizedModule T M)).Finite := by
  rw [← finite_weakAss_iff] at h ⊢
  refine Set.Finite.of_finite_image (h.subset ?_)
    (PrimeSpectrum.localization_comap_injective (Localization T) T).injOn
  rw [weakAss_localizedModule_eq_image T (M := M) |>.symm,
    ← weakAss_inter_image_eq_weakAss_localizedModule T (M := M)]
  exact fun p hp ↦ hp.1

/-- The scalars that annihilate a nonzero element of the localization `M_p` form a set covering
the maximal ideal of `R_p`;  if moreover `M_p` has finitely many weakly associated primes, that
maximal ideal is itself weakly associated to `M_p`. -/
private theorem isWeaklyAssociatedPrime_maximalIdeal_of_forall_exists_smul_pow_eq_zero
    {A : Type u} [CommRing A] [IsLocalRing A] {P : Type t} [AddCommGroup P] [Module A P]
    (hfin : (weaklyAssociatedPrimes A P).Finite)
    (hzd : ∀ c ∈ IsLocalRing.maximalIdeal A, ∃ (n : ℕ) (x : P), x ≠ 0 ∧ c ^ n • x = 0) :
    IsWeaklyAssociatedPrime A P (IsLocalRing.maximalIdeal A) := by
  classical
  have hcov : ∀ c ∈ IsLocalRing.maximalIdeal A, ∃ I ∈ weaklyAssociatedPrimes A P, c ∈ I := by
    intro c hc
    obtain ⟨n, x, hx, hcx⟩ := hzd c hc
    have hne : (A ∙ x).annihilator ≠ ⊤ := fun htop ↦ hx <| by
      have hone : (1 : A) ∈ (A ∙ x).annihilator := htop ▸ Submodule.mem_top
      simpa using (Submodule.mem_annihilator_span_singleton x 1).mp hone
    obtain ⟨⟨I, hI⟩⟩ := Ideal.nonempty_minimalPrimes hne
    refine ⟨I, ⟨x, hI⟩, hI.left.left.mem_of_pow_mem n ?_⟩
    exact hI.left.right ((Submodule.mem_annihilator_span_singleton x _).mpr hcx)
  set F : Finset (Ideal A) := hfin.toFinset with hF
  have hsub : (IsLocalRing.maximalIdeal A : Set A) ⊆ ⋃ I ∈ (F : Set (Ideal A)), (I : Set A) := by
    intro c hc
    obtain ⟨I, hI, hcI⟩ := hcov c hc
    exact Set.mem_biUnion (by rw [hF]; simpa using hI) hcI
  have hprime : ∀ I ∈ F, I ≠ ⊥ → I ≠ ⊥ → I.IsPrime := by
    intro I hI _ _
    have hIw : I ∈ weaklyAssociatedPrimes A P := by rw [hF] at hI; simpa using hI
    exact hIw.isPrime A P
  obtain ⟨I, hIF, hle⟩ := (Ideal.subset_union_prime (⊥ : Ideal A) ⊥ hprime).mp hsub
  have hIw : I ∈ weaklyAssociatedPrimes A P := by rw [hF] at hIF; simpa using hIF
  exact le_antisymm (IsLocalRing.le_maximalIdeal (hIw.isPrime A P).ne_top) hle ▸ hIw

/-- If `q` is minimal over the annihilator of `z` and `x` has image in `q`, then some power of `x`
kills `y • z` for a `y ∉ q`. -/
private theorem exists_notMem_pow_smul_smul_eq_zero
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {A : Type w} [AddCommGroup A] [Module R A] [Module S A] [IsScalarTower R S A]
    {q : Ideal S} {z : A} (hq : q ∈ (Submodule.span S {z}).annihilator.minimalPrimes) {x : R}
    (hx : algebraMap R S x ∈ q) : ∃ y ∉ q, ∃ n : ℕ, x ^ n • y • z = 0 := by
  obtain ⟨y, hy, n, hyn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hq hx
  refine ⟨y, hy, n, ?_⟩
  rw [← algebraMap_smul S, smul_smul, map_pow, mul_comm]
  exact (Submodule.mem_annihilator_span_singleton z _).mp hyn

/-- If `q` is minimal over the annihilator of `z`, `y ∉ q` and `a` is not in the contraction of
`q`, then `a • y • z ≠ 0`. -/
private theorem smul_smul_ne_zero_of_notMem_comap
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {A : Type w} [AddCommGroup A] [Module R A] [Module S A] [IsScalarTower R S A]
    {q : Ideal S} {z : A} (hq : q ∈ (Submodule.span S {z}).annihilator.minimalPrimes) {y : S}
    (hy : y ∉ q) {a : R} (ha : a ∉ q.comap (algebraMap R S)) : a • y • z ≠ 0 := by
  intro h
  have h0 : (algebraMap R S a * y) • z = 0 := by rwa [mul_smul, algebraMap_smul]
  have hqp : q.IsPrime := hq.left.left
  exact (hqp.mem_or_mem (hq.left.right
    ((Submodule.mem_annihilator_span_singleton z _).mpr h0))).elim ha hy

/-- If each `m x`, `x ∈ T`, is killed by some scalar outside a prime `p`, then a single scalar
outside `p` kills all of them. -/
private theorem exists_notMem_forall_smul_eq_zero
    {R : Type u} [CommRing R] {A : Type w} [AddCommGroup A] [Module R A] {ι : Type*}
    (p : Ideal R) [p.IsPrime] (T : Finset ι) (m : ι → A)
    (h : ∀ x ∈ T, ∃ a ∉ p, a • m x = 0) : ∃ a ∉ p, ∀ x ∈ T, a • m x = 0 := by
  classical
  choose! a ha hax using h
  refine ⟨∏ x ∈ T, a x, fun hmem ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx, hxp⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact ha x hx hxp
  · obtain ⟨c, hc⟩ : a x ∣ ∏ x' ∈ T, a x' := Finset.dvd_prod_of_mem a hx
    rw [hc, mul_comm, mul_smul, hax x hx, smul_zero]

/-- For a prime `q` of `S` weakly associated to `N ⊗[R] M` with contraction `p`, every element
of `p` has a power annihilating a nonzero element of the localization `M_p`. -/
private theorem exists_smul_pow_eq_zero_localizedModule_of_mem
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {N : Type w} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.Flat R N] {M : Type t} [AddCommGroup M] [Module R M]
    {q : Ideal S} {z : N ⊗[R] M}
    (hq : q ∈ (Submodule.span S {z}).annihilator.minimalPrimes)
    (p : Ideal R) [p.IsPrime] (hpq : q.comap (algebraMap R S) = p) {r : R} (hr : r ∈ p) :
    ∃ (n : ℕ) (x : LocalizedModule.AtPrime p M), x ≠ 0 ∧ (r ^ n) • x = 0 := by
  classical
  obtain ⟨y, hy, n, hrz'⟩ := exists_notMem_pow_smul_smul_eq_zero hq
    (x := r) (Ideal.mem_comap.mp (hpq ▸ hr))
  have hkey := fun a (ha : a ∉ p) ↦ smul_smul_ne_zero_of_notMem_comap hq hy (hpq ▸ ha)
  obtain ⟨T, hT0, hTsum⟩ := Module.Flat.exists_finset_tmul_of_smul_eq_zero (r ^ n) _ hrz'
  by_cases hall : ∀ x ∈ T,
      (LocalizedModule.mk x.2 (1 : p.primeCompl) : LocalizedModule.AtPrime p M) = 0
  · exfalso
    obtain ⟨a, ha, hax⟩ := exists_notMem_forall_smul_eq_zero p T (fun x ↦ x.2) fun x hx ↦ by
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl M)).mp
        (show LocalizedModule.mkLinearMap p.primeCompl M x.2 = 0 from hall x hx)
      exact ⟨s, s.2, hs⟩
    refine hkey a ha ?_
    rw [hTsum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hax x hx, TensorProduct.tmul_zero]
  · push Not at hall
    obtain ⟨x, hx, hxne⟩ := hall
    refine ⟨n, LocalizedModule.mk x.2 (1 : p.primeCompl), hxne, ?_⟩
    rw [LocalizedModule.smul'_mk, hT0 x hx, LocalizedModule.zero_mk]

/-- Every element of the maximal ideal of `R_p` annihilates, up to a power, a nonzero element of
`M_p`, for `p` the contraction of a prime `q` of `S` weakly associated to `N ⊗[R] M` and `N` flat
over `R`. -/
theorem exists_smul_pow_eq_zero_localizedModule_of_tensorProduct
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {N : Type w} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.Flat R N] {M : Type t} [AddCommGroup M] [Module R M]
    {q : Ideal S} (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q)
    (p : Ideal R) [p.IsPrime] (hpq : q.comap (algebraMap R S) = p)
    {c : Localization.AtPrime p} (hc : c ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    ∃ (n : ℕ) (x : LocalizedModule.AtPrime p M), x ≠ 0 ∧ c ^ n • x = 0 := by
  obtain ⟨z, hz⟩ := hq
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  have hr : r ∈ p := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ p r s).mp hc
  obtain ⟨n, x, hx, hrx⟩ := exists_smul_pow_eq_zero_localizedModule_of_mem hz p hpq hr
  refine ⟨n, x, hx, ?_⟩
  change IsLocalization.mk' (Localization.AtPrime p) r s ^ n • x = 0
  rw [IsLocalization.mk'_eq_mul_mk'_one, mul_pow, mul_comm, mul_smul, ← map_pow,
    algebraMap_smul, hrx, smul_zero]

/-- Let `N` be an `S`-module flat over `R`, and `M` an `R`-module with finitely many weakly
associated primes. Then a prime of `S` that is weakly associated to `N ⊗[R] M` lies over a prime of
`R` that is weakly associated to `M`. -/
theorem isWeaklyAssociatedPrime_comap_tensorProduct
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {N : Type w} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.Flat R N] {M : Type t} [AddCommGroup M] [Module R M]
    (hfin : (weaklyAssociatedPrimes R M).Finite) {q : Ideal S}
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsWeaklyAssociatedPrime R M (q.comap (algebraMap R S)) := by
  classical
  have hqp : q.IsPrime := hq.isPrime S (N ⊗[R] M)
  set p : Ideal R := q.comap (algebraMap R S) with hp
  have : p.IsPrime := hp ▸ Ideal.comap_isPrime (algebraMap R S) q
  have hloc : IsWeaklyAssociatedPrime (Localization.AtPrime p) (LocalizedModule.AtPrime p M)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) :=
    isWeaklyAssociatedPrime_maximalIdeal_of_forall_exists_smul_pow_eq_zero
      (finite_weaklyAssociatedPrimes_localizedModule p.primeCompl hfin)
      fun _ hc ↦ exists_smul_pow_eq_zero_localizedModule_of_tensorProduct hq p hp.symm hc
  exact (isWeaklyAssociatedPrime_iff_localization (M := M) p).mpr hloc

section ClosedFibre

open IsLocalRing

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]
  {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {M : Type t} [AddCommGroup M] [Module R M]

/-- A scalar acting injectively on the closed fibre of `N` is not a zerodivisor on
`N ⊗[R] M`. -/
private theorem injective_smul_of_mem_nonZeroSMulDivisors
    [Module.FinitePresentation S N] [Module.Flat R N]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation)
    {c : S} (hc : c ∈ nonZeroSMulDivisors S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))) :
    Function.Injective fun x : N ⊗[R] M ↦ c • x := by
  have h := DCAG.UniversalInjectivity.universallyInjectivePoly_lsmul_of_nonZeroSMulDivisors
    (N := N) hS ⟨c, hc⟩ M
  intro x y hxy
  exact h ((AlgebraTensorModule.smul_eq_lsmul_rTensor _ x).symm.trans
    (hxy.trans (AlgebraTensorModule.smul_eq_lsmul_rTensor _ y)))

/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, `N` a
finitely presented `S`-module flat over `R`, and `M` an `R`-module. If the maximal ideal of `S` is
weakly associated to `N ⊗[R] M`, then it is the annihilator of an element of `N ⧸ 𝔪N`. -/
theorem isStrictlyAssociatedPrime_maximalIdeal_quotient_of_isWeaklyAssociatedPrime_tensorProduct
    [Module.FinitePresentation S N] [Module.Flat R N]
    [IsNoetherianRing (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))]
    [Module.Finite (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation)
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) (maximalIdeal S)) :
    IsStrictlyAssociatedPrime S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N)))
      (maximalIdeal S) := by
  classical
  set I : Ideal S := Ideal.map (algebraMap R S) (maximalIdeal R) with hI
  set H := N ⧸ (I • (⊤ : Submodule S N)) with hH
  by_contra hcon
  have hndisj : ¬ Disjoint ((nonZeroSMulDivisors S H : Submonoid S) : Set S)
      ((maximalIdeal S : Ideal S) : Set S) := by
    intro hdisj
    obtain ⟨P, hP, hle⟩ :=
      (DCAG.UniversalInjectivity.localization_disjoint_iff_exists_assStacks
        (A := S) (M := H) I (maximalIdeal S)).mp hdisj
    exact hcon ((maximalIdeal.isMaximal S).eq_of_le hP.1.ne_top hle ▸ hP)
  obtain ⟨a, hareg, ham⟩ := Set.not_disjoint_iff.mp hndisj
  obtain ⟨z, hz⟩ := hq
  obtain ⟨y, hy, n, hzero⟩ := exists_notMem_pow_smul_smul_eq_zero hz (x := a) ham
  refine absurd (hz.left.right ?_) hy
  refine (Submodule.mem_annihilator_span_singleton z y).mpr ?_
  refine injective_smul_of_mem_nonZeroSMulDivisors (M := M) hS (pow_mem hareg n) ?_
  simpa using hzero

end ClosedFibre

end DCAG.WeaklyAssociatedPrimes
