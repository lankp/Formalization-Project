/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Weakly associated primes and finite ring maps

Let `R → S` be a ring map and `M` an `S`-module.

## Main results

* `weakAss_subset_comap_image_weakAss`: every prime of `R` that is weakly associated to `M` is the
  contraction of one of `S`.
* `comap_isWeaklyAssociatedPrime_of_finite`: if `S` is finite over `R`, then the contraction of a
  prime weakly associated to `M` is weakly associated to `M`.

## References

* [Stacks Project, Tag 05E1](https://stacks.math.columbia.edu/tag/05E1)
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type*} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- The inclusion `WeakAss_R(M) ⊆ f(WeakAss_S(M))`, for an arbitrary ring map: if `p` is weakly
associated to `M` as an `R`-module, then there is a prime `q` of `S`, weakly associated to `M` as
an `S`-module, with `g⁻¹(q) = p`. -/
theorem weakAss_subset_comap_image_weakAss
    (p : Ideal R) (h : IsWeaklyAssociatedPrime R M p) :
    ∃ q : Ideal S, IsWeaklyAssociatedPrime S M q
      ∧ Ideal.comap (algebraMap R S) q = p := by
  obtain ⟨m, hm⟩ := h
  rw [annihilator_comap (S := S) m] at hm
  obtain ⟨q, hq, hqcomap⟩ := Ideal.exists_minimalPrimes_comap_eq (algebraMap R S) p hm
  exact ⟨q, ⟨m, hq⟩, hqcomap⟩

/-! ### The inclusion `f(WeakAss_S(M)) ⊆ WeakAss_R(M)` for a finite ring map -/

/-- A prime `p` containing an ideal `I` is a *minimal* prime over `I` as soon as every `f ∈ p` has,
up to multiplication by some `s ∉ p`, a power lying in `I` (`∃ s ∉ p, ∃ n, s * f ^ n ∈ I`), that is,
as soon as `p Aₚ` is the radical of `I Aₚ`. -/
theorem minimalPrimes_of_radical_condition {A : Type*} [CommRing A] (I p : Ideal A)
    (hp : p.IsPrime) (hIp : I ≤ p)
    (h : ∀ f ∈ p, ∃ s ∉ p, ∃ n : ℕ, s * f ^ n ∈ I) : p ∈ I.minimalPrimes := by
  refine ⟨⟨hp, hIp⟩, ?_⟩
  rintro p' ⟨hp', hIp'⟩ hle
  intro f hf
  obtain ⟨s, hs, n, hsf⟩ := h f hf
  have hmem : s * f ^ n ∈ p' := hIp' hsf
  rcases hp'.mem_or_mem hmem with h1 | h2
  · exact absurd (hle h1) hs
  · exact hp'.mem_of_pow_mem n h2

/-- If `p` is a minimal prime over `I` and `x ∈ p`, then some power of `x` lies in `I` up to a
unit-at-`p` multiplier, `∃ y ∉ p, ∃ n, y * x ^ n ∈ I`. This is the statement that
`p Aₚ = rad(I Aₚ)` in elementary form. -/
theorem exists_mul_pow_mem_of_mem_minimalPrimes {A : Type*} [CommRing A] {I p : Ideal A}
    (hp : p ∈ I.minimalPrimes) {x : A} (hx : x ∈ p) : ∃ y ∉ p, ∃ n : ℕ, y * x ^ n ∈ I := by
  have : p.IsPrime := hp.left.left
  by_contra hcon
  push Not at hcon
  set T : Submonoid A := p.primeCompl ⊔ Submonoid.powers x with hT
  have hdisj : Disjoint (I : Set A) (T : Set A) := by
    rw [Set.disjoint_left]
    rintro z hzI hzT
    rw [SetLike.mem_coe, hT, Submonoid.mem_sup] at hzT
    obtain ⟨y, hy, w, hw, rfl⟩ := hzT
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff w x).mp hw
    exact hcon y hy n hzI
  obtain ⟨P, hP, hIP, hPdisj⟩ := Ideal.exists_le_prime_disjoint I T hdisj
  have hPle : P ≤ p := fun a ha ↦ by
    by_contra hap
    exact Set.disjoint_left.mp hPdisj ha (by rw [hT]; exact Submonoid.mem_sup_left hap)
  have hxP : x ∉ P := fun hxP ↦
    Set.disjoint_left.mp hPdisj hxP
      (by rw [hT]; exact Submonoid.mem_sup_right (Submonoid.mem_powers x))
  exact absurd (le_antisymm hPle (hp.right ⟨hP, hIP⟩ hPle))
    (ne_of_lt (lt_of_le_of_ne hPle (by rintro rfl; exact hxP hx)))

/-- `s` annihilates `c • m` exactly when `s * c` annihilates `m`. -/
private theorem mem_annihilator_smul_iff (m : M) (c s : S) :
    s ∈ (S ∙ c • m).annihilator ↔ s * c ∈ (S ∙ m).annihilator := by
  rw [Submodule.mem_annihilator_span_singleton, Submodule.mem_annihilator_span_singleton,
    smul_smul]

/-- Distinct primes of an integral algebra over the same prime are not contained in each other. -/
private theorem not_le_of_mem_primesOver [Algebra.IsIntegral R S] {q q' : Ideal S} [q.IsPrime]
    (hq' : q' ∈ (q.comap (algebraMap R S)).primesOver S) (hne : q' ≠ q) : ¬ q ≤ q' := fun hle ↦
  (Ideal.IsIntegral.under_lt_under (R := R) (hle.lt_of_ne hne.symm)).ne hq'.2.over

/-- If `q` is minimal over `Ann(m)` and contains `Ann(y • m)`, then it is minimal over
`Ann(y • m)`. -/
private theorem mem_minimalPrimes_annihilator_smul {q : Ideal S} {m : M}
    (hm : q ∈ (S ∙ m).annihilator.minimalPrimes) {y : S} (hy : (S ∙ y • m).annihilator ≤ q) :
    q ∈ (S ∙ y • m).annihilator.minimalPrimes :=
  ⟨⟨hm.1.1, hy⟩, fun _ h hle ↦ hm.2 ⟨h.1, le_trans (fun s hs ↦
    (mem_annihilator_smul_iff m y s).mpr (Ideal.mul_mem_right y _ hs)) h.2⟩ hle⟩

omit [Module R M] [IsScalarTower R S M] in
/-- Let `S` be finite over `R` and `q` weakly associated to `M`. Then there are `m' ∈ M` such that
`q` is minimal over `Ann_S(m')`, and `x ∈ S` outside every other prime over `R ∩ q` with
`x ^ t • m' = 0` for some `t`. -/
theorem exists_separating_witness_of_finite (hfin : Module.Finite R S)
    (q : Ideal S) (hq : IsWeaklyAssociatedPrime S M q) :
    ∃ (m' : M) (x : S) (t : ℕ),
      (S ∙ m').annihilator ≤ q ∧
      q ∈ (S ∙ m').annihilator.minimalPrimes ∧
      x ^ t • m' = 0 ∧
      (∀ q' ∈ (Ideal.comap (algebraMap R S) q).primesOver S, q' ≠ q → x ∉ q') := by
  obtain ⟨m, hm⟩ := hq
  have hqp : q.IsPrime := hm.left.left
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  obtain ⟨x, hxq, hxsep⟩ :
      ∃ x ∈ q, ∀ q' ∈ (q.comap (algebraMap R S)).primesOver S, q' ≠ q → x ∉ q' := by
    by_contra h
    push Not at h
    have hsub : (q : Set S) ⊆ ⋃ i ∈ (q.comap (algebraMap R S)).primesOver S \ {q}, (i : Set S) :=
      fun x hx ↦
        let ⟨q', hq', hne, hxq'⟩ := h x hx
        Set.mem_biUnion (x := q') ⟨hq', hne⟩ hxq'
    obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime_finite
      ((Algebra.QuasiFinite.finite_primesOver _).subset Set.sdiff_subset) q q
      fun i hi _ _ ↦ hi.1.1).mp hsub
    exact not_le_of_mem_primesOver hi.1 hi.2 hle
  obtain ⟨y, hy, t, hyt⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hm hxq
  rw [Submodule.mem_annihilator_span_singleton] at hyt
  have hKp : (S ∙ y • m).annihilator ≤ q := fun s hs ↦
    (hqp.mem_or_mem (hm.left.right ((mem_annihilator_smul_iff m y s).mp hs))).resolve_right hy
  refine ⟨y • m, x, t, hKp, ?_, ?_, hxsep⟩
  · exact mem_minimalPrimes_annihilator_smul hm hKp
  · rw [smul_smul, mul_comm, ← hyt]

/-- Let `S` be finite over `R`, `q` a minimal prime over `Ann_S(m')` and `p = R ∩ q`. Let `x ∈ S`
lie outside every other prime over `p`, with `x ^ t • m' = 0`. Then for every `f ∈ p` there are
`s ∉ p` and `n` with `s * f ^ n ∈ Ann_R(m')`. -/
theorem exists_radical_of_separating_witness (hfin : Module.Finite R S)
    (q : Ideal S) (m' : M) (x : S) (t : ℕ)
    (hmin : q ∈ (S ∙ m').annihilator.minimalPrimes)
    (hxt : x ^ t • m' = 0)
    (hsep : ∀ q' ∈ (Ideal.comap (algebraMap R S) q).primesOver S, q' ≠ q → x ∉ q') :
    ∀ f ∈ Ideal.comap (algebraMap R S) q, ∃ s ∉ Ideal.comap (algebraMap R S) q,
      ∃ n : ℕ, s * f ^ n ∈ (R ∙ m').annihilator := by
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hqp : q.IsPrime := hmin.left.left
  intro f hf
  set g := algebraMap R S with hg
  set b : S := g f with hb
  have hbq : b ∈ q := hf
  obtain ⟨y₀, hy₀, n₀, hy₀b⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hmin hbq
  set m2 : M := b ^ n₀ • m' with hm2
  set Ann' : Ideal S := (S ∙ m2).annihilator with hAnn'
  have hy₀Ann : y₀ ∈ Ann' := (mem_annihilator_smul_iff m' _ y₀).mpr hy₀b
  have hxtAnn : x ^ t ∈ Ann' := (mem_annihilator_smul_iff m' _ _).mpr
    (Ideal.mul_mem_right _ _ ((Submodule.mem_annihilator_span_singleton _ _).mpr hxt))
  have hclaim : ¬ Ideal.comap g Ann' ≤ Ideal.comap g q := by
    intro hle
    obtain ⟨Q, hQge, hQp, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.comap g q) Ann' hle
    have : Q.IsPrime := hQp
    have hQF : Q ∈ (Ideal.comap g q).primesOver S :=
      ⟨hQp, ⟨hQcomap.symm⟩⟩
    have hQne : Q ≠ q := fun hQeq ↦ hy₀ (hQeq ▸ hQge hy₀Ann)
    exact hsep Q hQF hQne (hQp.mem_of_pow_mem t (hQge hxtAnn))
  rw [IsConcreteLE.not_le_iff_exists] at hclaim
  obtain ⟨s', hs'Ann, hs'p⟩ := hclaim
  rw [Ideal.mem_comap] at hs'Ann hs'p
  refine ⟨s', hs'p, n₀, ?_⟩
  rw [annihilator_comap (S := S) m', Ideal.mem_comap]
  rw [hAnn', mem_annihilator_smul_iff] at hs'Ann
  rwa [map_mul, map_pow, ← hb]

/-- For a finite ring map and a prime `q` of `S` weakly associated to `M`, there is a witness
`m' : M` whose `R`-annihilator is contained in `p = comap g q` and satisfies the radical condition
at `p`. -/
theorem exists_witness_radical_of_finite (hfin : Module.Finite R S)
    (q : Ideal S) (hq : IsWeaklyAssociatedPrime S M q) :
    ∃ m' : M, (R ∙ m').annihilator ≤ Ideal.comap (algebraMap R S) q ∧
      ∀ f ∈ Ideal.comap (algebraMap R S) q, ∃ s ∉ Ideal.comap (algebraMap R S) q,
        ∃ n : ℕ, s * f ^ n ∈ (R ∙ m').annihilator := by
  obtain ⟨m', x, t, hannle, hmin, hxt, hsep⟩ :=
    exists_separating_witness_of_finite hfin q hq
  refine ⟨m', ?_, exists_radical_of_separating_witness hfin q m' x t hmin hxt hsep⟩
  rw [annihilator_comap (S := S) m']
  exact Ideal.comap_mono hannle

/-- The inclusion `f(WeakAss_S(M)) ⊆ WeakAss_R(M)` for a finite ring map: if `q` is a prime
of `S` weakly associated to `M` over `S`, then its contraction `g⁻¹(q)` is weakly associated
to `M` over `R`. -/
@[ega "IV 3.1.10.1" "Contraction inclusion"]
theorem comap_isWeaklyAssociatedPrime_of_finite (hfin : Module.Finite R S)
    (q : Ideal S) (hq : IsWeaklyAssociatedPrime S M q) :
    IsWeaklyAssociatedPrime R M (Ideal.comap (algebraMap R S) q) := by
  have := hq.isPrime
  have hp : (Ideal.comap (algebraMap R S) q).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨m', hle, hrad⟩ := exists_witness_radical_of_finite hfin q hq
  exact ⟨m', minimalPrimes_of_radical_condition _ _ hp hle hrad⟩

/-- Membership characterization: a prime `p` of `R` is weakly associated to `M` as an
`R`-module if and only if there is a prime `q` of `S`, weakly associated to `M` as an
`S`-module, whose contraction `φ⁻¹(q)` equals `p`. -/
theorem mem_weakAss_iff_exists_comap_of_finite (hfin : Module.Finite R S)
    (p : Ideal R) :
    IsWeaklyAssociatedPrime R M p
      ↔ ∃ q : Ideal S, IsWeaklyAssociatedPrime S M q ∧ Ideal.comap (algebraMap R S) q = p :=
  ⟨weakAss_subset_comap_image_weakAss p, fun ⟨q, hq, hqp⟩ ↦
    hqp ▸ comap_isWeaklyAssociatedPrime_of_finite hfin q hq⟩
