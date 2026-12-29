/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/WeaklyAssociated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Weakly associated primes

A prime is weakly associated to `M` if it is minimal over the annihilator of an element of `M`.

## Main results

* `isAssociatedPrime_tfae_of_fg`: a finitely generated prime is associated to `M` if and only if it
  is weakly associated to `M`.
* `associatedPrimes_eq_setOf_exists_mem_minimalPrimes_annihilator`: over a Noetherian ring,
  `Ass(M) = WeakAss(M)`.
* `Module.weaklyAssociatedPrimes_subset_of_injective`: `WeakAss(M) ⊆ WeakAss(M')` for an injective
  map `M → M'`.

## References

* [Stacks Project, Tag 0548](https://stacks.math.columbia.edu/tag/0548)
* [Stacks Project, Tag 058A](https://stacks.math.columbia.edu/tag/058A)
-/

@[expose] public section

namespace DCAG.AssociatedPrimes.WeakComparison

open Submodule

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
  {p I J : Ideal R} {N : Submodule R M} {x : M}

/-- Minimality over an ideal is inherited by an intermediate ideal: if `p` is minimal among the
primes containing `I` and `I ≤ J ≤ p`, then `p` is minimal among the primes containing `J`. -/
private theorem mem_minimalPrimes_of_le_of_le (hp : p ∈ I.minimalPrimes) (hIJ : I ≤ J)
    (hJp : J ≤ p) : p ∈ J.minimalPrimes :=
  ⟨⟨hp.1.1, hJp⟩, fun _ hq hqp => hp.2 ⟨hq.1, hIJ.trans hq.2⟩ hqp⟩

/-- Sharpening of `Ideal.exists_mul_mem_of_mem_minimalPrimes`: if `p` is minimal among the primes
containing `I` and `z ∈ p`, then `z` becomes nilpotent in `I` after multiplication by a single
element *outside `p`*, i.e. `y * z ^ n ∈ I` for some `y ∉ p` and some `n`. Equivalently, the
radical of `I R_p` is `p R_p`. -/
private theorem exists_notMem_mul_pow_mem_of_mem_minimalPrimes (hp : p ∈ I.minimalPrimes)
    {z : R} (hz : z ∈ p) : ∃ y ∉ p, ∃ n : ℕ, y * z ^ n ∈ I := by
  have hp' : p.IsPrime := hp.1.1
  have hnd : ¬ Disjoint (I : Set R) (p.primeCompl ⊔ Submonoid.powers z : Submonoid R) := by
    intro hd
    obtain ⟨q, hq, hIq, hqd⟩ := Ideal.exists_le_prime_disjoint I _ hd
    have hqp : q ≤ p := fun w hw =>
      not_not.mp fun hwp => Set.disjoint_left.mp hqd hw (Submonoid.mem_sup_left hwp)
    exact Set.disjoint_left.mp hqd (hp.2 ⟨hq, hIq⟩ hqp hz)
      (Submonoid.mem_sup_right (Submonoid.mem_powers z))
  obtain ⟨w, hwI, hwS⟩ := Set.not_disjoint_iff.mp hnd
  obtain ⟨y, hy, -, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hwS
  exact ⟨y, hy, n, hwI⟩

/-- Multiplying an element by a scalar can only enlarge its colon ideal. -/
private theorem colon_le_colon_smul (N : Submodule R M) (c : R) (x : M) :
    N.colon {x} ≤ N.colon {c • x} := fun r hr => by
  rw [mem_colon_singleton] at hr ⊢
  rw [smul_comm]
  exact N.smul_mem c hr

/-- Minimality of `p` over a colon ideal survives passing from `x` to a scalar multiple `c • x`, as
soon as the enlarged colon ideal is still contained in `p`. -/
private theorem mem_minimalPrimes_colon_smul (hx : p ∈ (N.colon {x}).minimalPrimes) {c : R}
    (hc : N.colon {c • x} ≤ p) : p ∈ (N.colon {c • x}).minimalPrimes :=
  mem_minimalPrimes_of_le_of_le hx (colon_le_colon_smul N c x) hc

/-- For a scalar `y ∉ p` the containment `N : y • x ≤ p` is automatic, by primality: minimality of
`p` over a colon ideal survives multiplying the element by any scalar outside `p`. This is the one
place the localization at `p` is used, one element at a time. -/
private theorem mem_minimalPrimes_colon_smul_of_notMem (hx : p ∈ (N.colon {x}).minimalPrimes)
    {y : R} (hy : y ∉ p) : p ∈ (N.colon {y • x}).minimalPrimes :=
  mem_minimalPrimes_colon_smul hx fun r hr => by
    rw [mem_colon_singleton, smul_smul] at hr
    exact (hx.1.1.mem_or_mem (hx.1.2 (mem_colon_singleton.mpr hr))).resolve_right hy

/-- Exponent reduction: if `p` is minimal over the colon ideal `N : x` and some power of `g`
carries `x` into `N`, then `g` itself carries a scalar multiple `c • x` into `N`, with `p` still
minimal over `N : c • x`. -/
private theorem exists_smul_mem_of_pow_smul_mem {g : R} (n : ℕ) (x : M)
    (hx : p ∈ (N.colon {x}).minimalPrimes) (h : g ^ n • x ∈ N) :
    ∃ c : R, p ∈ (N.colon {c • x}).minimalPrimes ∧ g • (c • x) ∈ N := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at h
    simp [show N.colon {x} = ⊤ by simpa using h, Ideal.minimalPrimes_top] at hx
  | succ n ih =>
    by_cases hgx : N.colon {g • x} ≤ p
    · obtain ⟨c, hc, hgc⟩ := ih (g • x) (mem_minimalPrimes_colon_smul hx hgx)
        (by rw [smul_smul, ← pow_succ]; exact h)
      exact ⟨c * g, by rwa [mul_smul], by rwa [mul_smul]⟩
    · obtain ⟨y, hy, hyp⟩ := IsConcreteLE.not_le_iff_exists.mp hgx
      refine ⟨y, mem_minimalPrimes_colon_smul_of_notMem hx hyp, ?_⟩
      rw [smul_comm]
      exact mem_colon_singleton.mp hy

/-- One generator at a time: if `p` is minimal over `N : x` and `g ∈ p`, then `g` carries some
scalar multiple `c • x` into `N`, with `p` still minimal over `N : c • x`. -/
private theorem exists_smul_mem_of_mem_minimalPrimes (hx : p ∈ (N.colon {x}).minimalPrimes)
    {g : R} (hg : g ∈ p) :
    ∃ c : R, p ∈ (N.colon {c • x}).minimalPrimes ∧ g • (c • x) ∈ N := by
  obtain ⟨y, hy, n, hyn⟩ := exists_notMem_mul_pow_mem_of_mem_minimalPrimes hx hg
  obtain ⟨c, hc, hgc⟩ := exists_smul_mem_of_pow_smul_mem n (y • x)
    (mem_minimalPrimes_colon_smul_of_notMem hx hy)
    (by rw [smul_smul, mul_comm]; exact mem_colon_singleton.mp hyn)
  exact ⟨c * y, by rwa [mul_smul], by rwa [mul_smul]⟩

/-- Finitely many generators at a time: if `p` is minimal over `N : x` and `s` is a finite subset
of `p`, then every element of `s` carries some scalar multiple `c • x` into `N`, with `p` still
minimal over `N : c • x`. -/
private theorem exists_forall_smul_mem_of_mem_minimalPrimes {s : Finset R} (hs : ∀ g ∈ s, g ∈ p)
    (x : M) (hx : p ∈ (N.colon {x}).minimalPrimes) :
    ∃ c : R, p ∈ (N.colon {c • x}).minimalPrimes ∧ ∀ g ∈ s, g • (c • x) ∈ N := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨1, by rwa [one_smul], by simp⟩
  | insert a s _ ih =>
    obtain ⟨c₁, hc₁, hs₁⟩ := ih (fun g hg => hs g (Finset.mem_insert_of_mem hg)) x hx
    obtain ⟨c₂, hc₂, ha⟩ := exists_smul_mem_of_mem_minimalPrimes hc₁
      (hs a (Finset.mem_insert_self a s))
    refine ⟨c₂ * c₁, by rwa [mul_smul], fun g hg => ?_⟩
    rw [mul_smul]
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ha
    · rw [smul_comm]
      exact N.smul_mem c₂ (hs₁ g hg)

/-- The content of Stacks 058A, for the colon ideal of an arbitrary submodule: a finitely generated
prime which is minimal among the primes containing `N : x` *is* a colon ideal `N : x'`. This is
`Submodule.exists_eq_colon_of_mem_minimalPrimes` with `IsNoetherianRing R` weakened to `p.FG`. -/
private theorem exists_eq_colon_of_fg_of_mem_minimalPrimes (hp : p.FG)
    (hx : p ∈ (N.colon {x}).minimalPrimes) : ∃ x' : M, p = N.colon {x'} := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨c, hc, hs'⟩ := exists_forall_smul_mem_of_mem_minimalPrimes
    (fun g hg => hs ▸ Ideal.subset_span hg) x hx
  refine ⟨c • x, le_antisymm ?_ hc.1.2⟩
  rw [← hs, Ideal.span_le]
  exact fun g hg => mem_colon_singleton.mpr (hs' g hg)

/-- **Stacks 058A.** Let `R` be a ring, `M` an `R`-module and `p` a finitely generated ideal of
`R`. Then `p ∈ Ass(M)`, i.e. `p` is prime and is the annihilator of an element of `M`, iff `p` is
an associated prime of `M` in Mathlib's sense (the radical of the annihilator of an element), iff
`p ∈ WeakAss(M)`, i.e. `p` is minimal among the primes containing the annihilator of an element of
`M`. -/
@[stacks 058A]
public theorem _root_.isAssociatedPrime_tfae_of_fg {R : Type*} [CommSemiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] {p : Ideal R} (hp : p.FG) :
    List.TFAE [(p.IsPrime ∧ ∃ m : M, p = (R ∙ m).annihilator),
      IsAssociatedPrime p M,
      ∃ m : M, p ∈ (R ∙ m).annihilator.minimalPrimes] := by
  simp only [← Submodule.bot_colon' (R := R)]
  tfae_have 1 → 2 := by
    rintro ⟨hp', m, rfl⟩
    exact ⟨hp', m, hp'.radical.symm⟩
  tfae_have 2 → 3 := by
    rintro ⟨hp', m, hm⟩
    exact ⟨m, by rw [← Ideal.radical_minimalPrimes, ← hm,
      Ideal.minimalPrimes_eq_subsingleton_self]; rfl⟩
  tfae_have 3 → 1 := fun ⟨m, hm⟩ => ⟨hm.1.1, exists_eq_colon_of_fg_of_mem_minimalPrimes hp hm⟩
  tfae_finish

end DCAG.AssociatedPrimes.WeakComparison

@[expose] public section

/-- **Stacks 058A**, the Noetherian case. Let `R` be a Noetherian ring and `M` an `R`-module. Then
`Ass(M) = WeakAss(M)`: a prime of `R` is the radical of the annihilator of an element of `M` if and
only if it is minimal among the primes containing the annihilator of an element of `M`. -/
@[stacks 058A]
public theorem associatedPrimes_eq_setOf_exists_mem_minimalPrimes_annihilator {R : Type*}
    [CommSemiring R] [IsNoetherianRing R] {M : Type*} [AddCommMonoid M] [Module R M] :
    associatedPrimes R M =
      {p : Ideal R | ∃ m : M, p ∈ (R ∙ m).annihilator.minimalPrimes} := by
  have hann : ∀ m : M, (R ∙ m).annihilator = Submodule.colon ⊥ {m} := fun m =>
    (Submodule.bot_colon' (R := R) (S := {m})).symm
  ext p
  constructor
  · rintro ⟨hp, m, hm⟩
    refine ⟨m, ?_⟩
    rw [hann m]
    refine ⟨⟨hp, hm ▸ Ideal.le_radical⟩, fun q hq _ => ?_⟩
    rw [hm]
    exact hq.1.radical_le_iff.mpr hq.2
  · rintro ⟨m, hm⟩
    rw [hann m] at hm
    obtain ⟨m', hm'⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hm
    have hp : p.IsPrime := hm.1.1
    exact ⟨hp, m', by rw [← hm']; exact hp.radical.symm⟩

end

@[expose] public section

end

@[expose] public section

namespace DCAG.AssociatedPrimes.WeakExactness

section Helpers

variable {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- An injective linear map preserves the annihilator of an element. -/
private theorem annihilator_span_singleton_map_of_injective {f : M →ₗ[R] N}
    (hf : Function.Injective f) (m : M) : (R ∙ f m).annihilator = (R ∙ m).annihilator := by
  ext r
  simp only [Submodule.mem_annihilator_span_singleton, ← map_smul, LinearMap.map_eq_zero_iff f hf]

end Helpers

end DCAG.AssociatedPrimes.WeakExactness

end

@[expose] public section

/-- **Stacks 0548**, first inclusion. Let `R` be a ring and let `f : M →ₗ[R] M'` be an injective
map of `R`-modules. Then `WeakAss(M) ⊆ WeakAss(M')`, where `WeakAss(N)` is the set of primes of `R`
minimal over the annihilator of an element of `N`. -/
@[stacks 0548]
public theorem Module.weaklyAssociatedPrimes_subset_of_injective
    {R : Type*} [CommSemiring R] {M M' : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Injective f) :
    {p : Ideal R | ∃ m : M, p ∈ (R ∙ m).annihilator.minimalPrimes} ⊆
      {p : Ideal R | ∃ m : M', p ∈ (R ∙ m).annihilator.minimalPrimes} := by
  rintro p ⟨m, hm⟩
  refine ⟨f m, ?_⟩
  rwa [DCAG.AssociatedPrimes.WeakExactness.annihilator_span_singleton_map_of_injective hf]

end
