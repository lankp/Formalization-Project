/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/AssociatedPrimesHomogeneous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.FinitelyGenerated

/-!
# Associated primes of a homogeneous ideal are homogeneous

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a nonnegatively graded commutative ring and let `I` be a homogeneous
ideal of `A`. This file proves that every prime of the form `(I : x) = {r | r * x ∈ I}` is again
homogeneous, and deduces that every associated prime of `I` is homogeneous.

## Main results

* `DCAG.GradedRing.proj_mul_left_eq`: the degree-`(j + m)` component of `y * x`, for `y`
  homogeneous of degree `j`, is `y` times the degree-`m` component of `x`.
* `DCAG.GradedRing.mul_mem_isHomogeneous_iff_forall_proj`: for `y` homogeneous, `y * x` lies in
  a homogeneous ideal exactly when `y` times each homogeneous component of `x` does.

## Implementation notes

The proof needs no Noetherian hypothesis and no finiteness; only the corollary does, and there
only to remove the radical from Mathlib's definition of `Submodule.IsAssociatedPrime`, via
`Submodule.isAssociatedPrime_iff`.

Write `x_n` for the degree-`n` component of `x` and `p = (I : x)`. The argument is:

* the colon ideal is unchanged when `x` is altered by an element of `I`
  (`colon_singleton_eq_of_sub_mem`), so `x` may be *trimmed*: every component of `x` lying in `I`
  may be deleted (`exists_trimmed_colon_singleton_eq`, which needs no homogeneity of `I`, the
  deleted components being individually in `I`). A trimmed `x` has the property that each of its
  *nonzero* components lies outside `I`;
* among all trimmed `x` with `(I : x) = p`, choose one whose decomposition has the fewest nonzero
  components. If `b` is homogeneous and `b ∉ p` then `(I : b * x) = p` as well, because `p` is
  prime; so if `b` killed one component of `x` modulo `I`, trimming `b * x` would produce a
  competitor with strictly fewer components. Hence for homogeneous `b ∉ p` and every nonzero
  component `x_m`, the product `b * x_m` lies outside `I`;
* let `n₀` be the top degree of `x` and let `r ∈ p` have top degree `g`. The degree-`(g + n₀)`
  component of `r * x` is `r_g * x_{n₀}` (`proj_mul_top`), and it lies in `I` because `I` is
  homogeneous. By the previous step `r_g ∈ p`, so `r - r_g ∈ p` has strictly smaller support, and
  induction on the size of the support puts every component of `r` in `p`.

The top-degree product formula is proved here as a private lemma over `ℕ`. Its general form for an
ordered index monoid already exists as `DCAG.GradedRing.proj_mul_of_unique_pair`, but that
declaration lives in `StacksFrontier/AlgebraicGeometry/ProjIdealSheaf/HomogeneousGenerator.lean`,
whose import closure is the whole `Proj` development; a `StacksFrontier/RingTheory/` module must not
depend on that. Promoting the general lemma into this directory is the right repo-tier fix; it is
reported rather than done here, because it would move a declaration out of a reviewed file.

Extremal degrees are produced as existence statements rather than as `Finset.max'` of the support,
so that the decidability instance `∀ i (y : 𝒜 i), Decidable (y ≠ 0)` stays inside the proofs where
`classical` supplies it — the convention
`StacksFrontier/AlgebraicGeometry/ProjIdealSheaf/HomogeneousGenerator.lean` already uses.

Saturation is written out as the hypothesis
`∀ x, (∃ N, ∀ y ∈ 𝒜 N, y * x ∈ I) → x ∈ I` rather than introduced as a predicate. The notion
already has several ad-hoc spellings in this repository — the set
`{x | ∃ n, ∀ y ∈ 𝒜 n, y * x ∈ I}` in
`StacksFrontier/AlgebraicGeometry/ProjSaturation/Quotient.lean` and the `𝒜₊`-power-torsion form
in `library/SchemeTheory/CohomologyOfSchemes/ProjSaturation/Basic.lean` — and coining a name here
would
make a fourth.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
-/

@[expose] public section

open DirectSum SetLike GradedRing

namespace DCAG.GradedRing

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

variable (𝒜 : ℕ → σ) [_root_.GradedRing 𝒜]

/-- **The homogeneous components of `y * x` for `y` homogeneous of degree `j`.** The degree-`j + m`
component of `y * x` is `y` times the degree-`m` component of `x`. -/
theorem proj_mul_left_eq {y : A} {j : ℕ} (hy : y ∈ 𝒜 j) (x : A) (m : ℕ) :
    proj 𝒜 (j + m) (y * x) = y * proj 𝒜 m x := by
  rw [mul_comm y x, _root_.proj_mul_eq 𝒜 x y j (j + m) hy (Nat.le_add_right j m),
    show j + m - j = m from by omega, mul_comm]

/-- **A product with a homogeneous element lies in a homogeneous ideal exactly when all the
degreewise products do.** -/
theorem mul_mem_isHomogeneous_iff_forall_proj {I : Ideal A} (hI : Ideal.IsHomogeneous 𝒜 I)
    {y : A} {j : ℕ} (hy : y ∈ 𝒜 j) (x : A) :
    y * x ∈ I ↔ ∀ m : ℕ, y * proj 𝒜 m x ∈ I := by
  classical
  refine ⟨fun h m => ?_, fun h => ?_⟩
  · have hmem := hI (j + m) h
    rw [← GradedRing.proj_apply, proj_mul_left_eq 𝒜 hy x m] at hmem
    exact hmem
  · have hmul : y * x = ∑ m ∈ (decompose 𝒜 x).support, y * (decompose 𝒜 x m : A) := by
      rw [← Finset.mul_sum, DirectSum.sum_support_decompose 𝒜 x]
    rw [hmul]
    refine Ideal.sum_mem _ fun m _ => ?_
    rw [← GradedRing.proj_apply]
    exact h m

end DCAG.GradedRing

end
