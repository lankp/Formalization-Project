/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

/-!
# Linear maps between the cyclic modules of finite length over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `t` and `F n = R ⧸ (t ^ n)`. For `m ≤ n` the
modules of linear maps `F m ⟶ F n` and `F n ⟶ F m` have length `m`. Hence every linear map `F m ⟶ F
(n + 1)` factors through the injection `F n ⟶ F (n + 1)` given by the multiplication by `t`, and
every linear map `F (n + 1) ⟶ F m` factors through the projection `F (n + 1) ⟶ F n`. This is the
first statement of [CS12, Lemma 3.3].

## Main definitions

* `IsDiscreteValuationRing.mulPow`: the injection `R ⧸ (t ^ n) ⟶ R ⧸ (t ^ (n + 1))`.
* `IsDiscreteValuationRing.quotPow`: the projection `R ⧸ (t ^ (n + 1)) ⟶ R ⧸ (t ^ n)`.

## Main results

* `IsDiscreteValuationRing.length_linearMap_quotient_pow`,
  `IsDiscreteValuationRing.length_linearMap_quotient_pow'`: the lengths.
* `IsDiscreteValuationRing.exists_mulPow_comp_eq`,
  `IsDiscreteValuationRing.exists_comp_quotPow_eq`: the two factorizations.

## References

* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Lemma 3.3.
-/

@[expose] public section

open Ideal

/-- An injective linear map between modules of the same finite length is surjective, as a proper
submodule has smaller length. -/
private theorem LinearMap.surjective_of_length_eq {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f)
    (h : Module.length R M = Module.length R N) (h' : Module.length R N ≠ ⊤) :
    Function.Surjective f := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 h')
  by_contra hs
  exact ((LinearEquiv.ofInjective f hf).length_eq.symm.trans h).not_lt
    (Submodule.length_lt (mt LinearMap.range_eq_top.1 hs))

namespace IsDiscreteValuationRing

variable {R : Type*} [CommRing R]

section Maps

variable (t : R) (n : ℕ)

/-- The linear map `R ⧸ (t ^ n) ⟶ R ⧸ (t ^ (n + 1))` given by the multiplication by `t`. -/
def mulPow : (R ⧸ span {t ^ n}) →ₗ[R] R ⧸ span {t ^ (n + 1)} :=
  Submodule.mapQ _ _ (LinearMap.mulLeft R t) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_span_singleton.1 hx
    exact mem_span_singleton.2 ⟨y, by simp; ring⟩

/-- The projection `R ⧸ (t ^ (n + 1)) ⟶ R ⧸ (t ^ n)`. -/
def quotPow : (R ⧸ span {t ^ (n + 1)}) →ₗ[R] R ⧸ span {t ^ n} :=
  Submodule.factor (span_singleton_le_span_singleton.2 (pow_dvd_pow t n.le_succ))

/-- The map $R/(t^n) \to R/(t^{n+1})$ given by the multiplication by $t$ sends the class of $x$ to
the class of $t x$. -/
theorem mulPow_mk (x : R) :
    mulPow t n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (t * x) := rfl

/-- The projection $R/(t^{n+1}) \to R/(t^n)$ sends the class of $x$ to the class of $x$. -/
theorem quotPow_mk (x : R) :
    quotPow t n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- The projection $R/(t^{n+1}) \to R/(t^n)$ is surjective. -/
theorem quotPow_surjective : Function.Surjective (quotPow t n) :=
  Submodule.factor_surjective (span_singleton_le_span_singleton.2 (pow_dvd_pow t n.le_succ))

variable {t}

/-- If $t$ is a nonzerodivisor of the commutative ring $R$, the map $R/(t^n) \to R/(t^{n+1})$ given
by the multiplication by $t$ is injective. -/
theorem mulPow_injective (ht : t ∈ nonZeroDivisors R) : Function.Injective (mulPow t n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mulPow_mk, Submodule.Quotient.mk_eq_zero, mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_span_singleton.2
    ⟨y, (mul_cancel_left_mem_nonZeroDivisors ht).1 (by rw [hy]; ring)⟩)

/-- The sequence `R ⧸ (t) ⟶ R ⧸ (t ^ 2) ⟶ R ⧸ (t)` is exact. -/
theorem exact_mulPow_quotPow_one : Function.Exact (mulPow t 1) (quotPow t 1) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotPow_mk, Submodule.Quotient.mk_eq_zero, mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Submodule.Quotient.mk y, by rw [mulPow_mk, pow_one]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mulPow_mk, Submodule.Quotient.eq, mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨y - t * z, by linear_combination -hz⟩

end Maps

variable [IsDomain R] [IsDiscreteValuationRing R] {t : R} (ht : Irreducible t)

include ht

/-- For an irreducible element $t$ of a discrete valuation ring $R$, the $R$-module $R/(t^n)$ has
length $n$. -/
theorem length_quotient_span_pow (n : ℕ) : Module.length R (R ⧸ span {t ^ n}) = n := by
  rw [← span_singleton_pow, ← ht.maximalIdeal_eq]
  exact length_quotient_pow_maximalIdeal R n

/-- **The module of linear maps `R ⧸ (t ^ n) ⟶ R ⧸ (t ^ m)` has length `m`**, for `m ≤ n`: a linear
map is given by the image of `1`, which is arbitrary. -/
theorem length_linearMap_quotient_pow' {m n : ℕ} (h : m ≤ n) :
    Module.length R ((R ⧸ span {t ^ n}) →ₗ[R] R ⧸ span {t ^ m}) = m := by
  let ev : ((R ⧸ span {t ^ n}) →ₗ[R] R ⧸ span {t ^ m}) →ₗ[R] R ⧸ span {t ^ m} :=
    LinearMap.applyₗ (Submodule.Quotient.mk 1)
  have hinj : Function.Injective ev := fun f g h ↦
    Submodule.linearMap_qext _ (LinearMap.ext_ring h)
  have hsurj : Function.Surjective ev := fun y ↦ by
    have hy : span {t ^ n} ≤ LinearMap.ker (LinearMap.toSpanSingleton R _ y) := fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right _ _
        (span_singleton_le_span_singleton.2 (pow_dvd_pow t h) hx))
    exact ⟨Submodule.liftQ _ _ hy, one_smul R y⟩
  rw [(LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩).length_eq, length_quotient_span_pow ht]

/-- **The module of linear maps `R ⧸ (t ^ m) ⟶ R ⧸ (t ^ n)` has length `m`**, for `m ≤ n`: it is
isomorphic to `R ⧸ (t ^ m)`, an element `y` of which gives the multiplication by
`t ^ (n - m) * y`. -/
theorem length_linearMap_quotient_pow {m n : ℕ} (h : m ≤ n) :
    Module.length R ((R ⧸ span {t ^ m}) →ₗ[R] R ⧸ span {t ^ n}) = m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have ht' (n : ℕ) : t ^ n ≠ 0 := pow_ne_zero n ht.ne_zero
  let e : (R ⧸ span {t ^ m}) →ₗ[R] R ⧸ span {t ^ (m + d)} :=
    Submodule.mapQ _ _ (LinearMap.mulLeft R (t ^ d)) fun x hx ↦ by
      obtain ⟨y, rfl⟩ := mem_span_singleton.1 hx
      exact mem_span_singleton.2 ⟨y, by simp; ring⟩
  have he : Function.Injective e := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy⟩ := mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_span_singleton.2
      ⟨y, mul_left_cancel₀ (ht' d) (by simpa [pow_add, mul_assoc, mul_left_comm] using hy)⟩)
  let c : ((R ⧸ span {t ^ m}) →ₗ[R] R ⧸ span {t ^ m}) →ₗ[R] _ := e.compRight R
  have hinj : Function.Injective c := fun g g' hg ↦
    LinearMap.ext fun x ↦ he (LinearMap.congr_fun hg x)
  have hsurj : Function.Surjective c := fun f ↦ by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk 1))
    have h₀ : t ^ m • f (Submodule.Quotient.mk 1) = 0 := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).2 (mem_span_singleton.2 (by simp)), map_zero]
    rw [← hz] at h₀
    obtain ⟨y, hy⟩ := mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h₀)
    have hy' : t ^ d * y = z := mul_left_cancel₀ (ht' m) (by
      rw [← mul_assoc, ← pow_add]
      exact hy.symm)
    refine ⟨Submodule.mapQ _ _ (LinearMap.mulLeft R y) fun x hx ↦ Ideal.mul_mem_left _ y hx,
      Submodule.linearMap_qext _ (LinearMap.ext_ring (Eq.trans ?_ hz))⟩
    exact congr_arg Submodule.Quotient.mk (by simp [hy'])
  rw [← (LinearEquiv.ofBijective c ⟨hinj, hsurj⟩).length_eq,
    length_linearMap_quotient_pow' ht le_rfl]

/-- **The first statement of [CS12, Lemma 3.3]**, first factorization: for `m ≤ n`, every linear map
`R ⧸ (t ^ m) ⟶ R ⧸ (t ^ (n + 1))` factors
through the injection `R ⧸ (t ^ n) ⟶ R ⧸ (t ^ (n + 1))`. The composition with the injection is an
injective map of modules of length `m`. -/
theorem exists_mulPow_comp_eq {m n : ℕ} (h : m ≤ n)
    (f : (R ⧸ span {t ^ m}) →ₗ[R] R ⧸ span {t ^ (n + 1)}) :
    ∃ g : (R ⧸ span {t ^ m}) →ₗ[R] R ⧸ span {t ^ n}, mulPow t n ∘ₗ g = f := by
  have hinj : Function.Injective
      ((mulPow t n).compRight R : ((R ⧸ span {t ^ m}) →ₗ[R] _) →ₗ[R] _) := fun g g' hg ↦
    LinearMap.ext fun x ↦ mulPow_injective n (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
      (LinearMap.congr_fun hg x)
  refine LinearMap.surjective_of_length_eq hinj ?_ ?_ f
  · rw [length_linearMap_quotient_pow ht h, length_linearMap_quotient_pow ht (h.trans n.le_succ)]
  · rw [length_linearMap_quotient_pow ht (h.trans n.le_succ)]
    exact ENat.natCast_ne_top m

/-- **The first statement of [CS12, Lemma 3.3]**, second factorization: for `m ≤ n`, every linear
map `R ⧸ (t ^ (n + 1)) ⟶ R ⧸ (t ^ m)` factors
through the projection `R ⧸ (t ^ (n + 1)) ⟶ R ⧸ (t ^ n)`. The composition with the projection is an
injective map of modules of length `m`. -/
theorem exists_comp_quotPow_eq {m n : ℕ} (h : m ≤ n)
    (f : (R ⧸ span {t ^ (n + 1)}) →ₗ[R] R ⧸ span {t ^ m}) :
    ∃ g : (R ⧸ span {t ^ n}) →ₗ[R] R ⧸ span {t ^ m}, g ∘ₗ quotPow t n = f := by
  have hinj : Function.Injective ((quotPow t n).lcomp R (R ⧸ span {t ^ m})) := fun g g' hg ↦
    LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := quotPow_surjective t n x
      exact LinearMap.congr_fun hg x
  refine LinearMap.surjective_of_length_eq hinj ?_ ?_ f
  · rw [length_linearMap_quotient_pow' ht h,
      length_linearMap_quotient_pow' ht (h.trans n.le_succ)]
  · rw [length_linearMap_quotient_pow' ht (h.trans n.le_succ)]
    exact ENat.natCast_ne_top m

end IsDiscreteValuationRing
