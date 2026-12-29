/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/AwayDirectLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra

/-!
# The degree-zero localization at a homogeneous element as a direct limit

Let `A` be a graded ring with grading `𝒜 : ι → σ` and let `a ∈ 𝒜 d` be homogeneous. Mathlib's
`HomogeneousLocalization.Away 𝒜 a` is the degree-zero part of `A[1/a]`, whose elements are the
fractions `x / aⁿ` with `x ∈ 𝒜 (n • d)` (`HomogeneousLocalization.Away.mk`). This file identifies
it with the direct limit of the system

`𝒜 0 → 𝒜 d → 𝒜 (2 • d) → ⋯`,

the map `𝒜 (n • d) → 𝒜 ((n + 1) • d)` being multiplication by `a`, the fraction `x / aⁿ`
corresponding to `x` in the `n`-th term.

Concretely this is the pair of statements that a fraction may always be rewritten over a larger
power of `a`, so that finitely many fractions can be put over a common denominator, and that a
fraction vanishes exactly when a power of `a` annihilates its numerator.

## Main definitions

* `HomogeneousLocalization.Away.mkLinearMap` is `x ↦ x / aⁿ` as a map out of the `n`-th term.

## Main results

* `HomogeneousLocalization.Away.mk_eq_mk_iff` and
  `HomogeneousLocalization.Away.mk_eq_zero_iff` describe equality of fractions.
* `HomogeneousLocalization.Away.mk_eq_mk_of_le`: a fraction rewritten over a larger power of `a`.

## Implementation notes

The elementary statements are proved for a grading by an arbitrary `SetLike` family of additive
subgroups, which is the generality Mathlib's `HomogeneousLocalization.Away.mk` has. The bundled
direct limit is stated for a grading by `R`-submodules, where the terms of the system and the
limit are `R`-modules: a `SetLike` family of additive subgroups carries no module structure over
the degree-zero part in Mathlib (there is no `Module ↥(𝒜 0) ↥(𝒜 i)` instance), so the system
could otherwise only be formed over `ℤ`.

The system is indexed by `ℕ` and its transition map from `n` to `m` is multiplication by
`a ^ (m - n)`; truncated subtraction keeps the map total and is harmless because it is only ever
used with `n ≤ m`. `HomogeneousLocalization.Away.directedSystem` is the pair of
`DirectedSystem` axioms for it.

Injectivity of the induced map out of the direct limit does **not** come from injectivity of the
maps `HomogeneousLocalization.Away.mkLinearMap` out of the individual terms — those are not
injective. It comes from `Module.DirectLimit.exists_of`: an element of the limit is the image of
some `x` in the `n`-th term, and if `x / aⁿ = 0` then `a ^ k * x = 0` for some `k`, which says
that `x` already dies at stage `n + k` of the system, hence was `0` in the limit.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01M8](https://stacks.math.columbia.edu/tag/01M8)
-/

@[expose] public noncomputable section

namespace HomogeneousLocalization.Away

universe u v w

/-! ### Fractions over a common denominator -/

section Elementary

variable {ι : Type u} {A : Type v} {σ : Type w} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]
  {d : ι} {a : A}

/-- Multiplying a homogeneous element of degree `n • d` by `a ^ k` lands in degree
`(n + k) • d`. -/
public theorem pow_mul_mem (ha : a ∈ 𝒜 d) {n : ℕ} {x : A} (hx : x ∈ 𝒜 (n • d)) (k : ℕ) :
    a ^ k * x ∈ 𝒜 ((n + k) • d) := by
  rw [add_smul, add_comm (n • d)]
  exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k ha) hx

/-- **Equality of two fractions.** `x / aⁿ = y / aᵐ` in `Away 𝒜 a` exactly when
`a ^ (k + m) * x = a ^ (k + n) * y` for some `k`. -/
public theorem mk_eq_mk_iff (ha : a ∈ 𝒜 d) (n m : ℕ) (x y : A)
    (hx : x ∈ 𝒜 (n • d)) (hy : y ∈ 𝒜 (m • d)) :
    Away.mk 𝒜 ha n x hx = Away.mk 𝒜 ha m y hy ↔
      ∃ k : ℕ, a ^ (k + m) * x = a ^ (k + n) * y := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  constructor
  · rintro ⟨⟨c, k, (rfl : a ^ k = c)⟩, hc⟩
    exact ⟨k, by simpa only [pow_add, mul_assoc] using hc⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨a ^ k, k, rfl⟩, by simpa only [pow_add, mul_assoc] using hk⟩

/-- **A fraction vanishes** exactly when some power of `a` annihilates its numerator. -/
public theorem mk_eq_zero_iff (ha : a ∈ 𝒜 d) (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) :
    Away.mk 𝒜 ha n x hx = 0 ↔ ∃ k : ℕ, a ^ k * x = 0 := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := s.property
    exact ⟨k, by simpa only [hk] using hs⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨a ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers a) k⟩, hk⟩

/-- **Rewriting a fraction over a larger power of `a`.** -/
public theorem mk_eq_mk_of_le (ha : a ∈ 𝒜 d) {n m : ℕ} (hnm : n ≤ m) (x : A)
    (hx : x ∈ 𝒜 (n • d)) (h : a ^ (m - n) * x ∈ 𝒜 (m • d)) :
    Away.mk 𝒜 ha m (a ^ (m - n) * x) h = Away.mk 𝒜 ha n x hx :=
  (mk_eq_mk_iff 𝒜 ha m n _ x h hx).mpr
    ⟨0, by rw [zero_add, zero_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm]⟩

end Elementary

end HomogeneousLocalization.Away

end
