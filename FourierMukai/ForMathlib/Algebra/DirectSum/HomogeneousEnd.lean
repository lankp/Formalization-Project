/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Endomorphisms of a graded module that raise degrees

The endomorphism of a direct sum `⨁ n, V n` with given components `V n →ₗ[R] V (n + d)`.

## Main definitions

* `DirectSum.homogeneousEnd`: the endomorphism of `⨁ n, V n` with components
  `χ n : V n →ₗ[R] V (n + d)`.

## Main results

* `DirectSum.homogeneousEnd_of`: its value on a homogeneous element.
* `DirectSum.commute_homogeneousEnd`: two such endomorphisms commute when their components do.

## Tags

graded module, direct sum, homogeneous endomorphism
-/

@[expose] public section

namespace DirectSum

variable {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] [Add ι] {V : ι → Type*}
  [∀ n, AddCommMonoid (V n)] [∀ n, Module R (V n)]

/-- The endomorphism of the graded module `⨁ n, V n` that raises degrees by `d`, with components
`χ n : V n →ₗ[R] V (n + d)`. -/
def homogeneousEnd (d : ι) (χ : ∀ n, V n →ₗ[R] V (n + d)) : Module.End R (⨁ n, V n) :=
  toModule R ι _ fun n ↦ lof R ι V (n + d) ∘ₗ χ n

/-- The endomorphism `homogeneousEnd d χ` sends `v` in degree `n` to `χ n v` in degree `n + d`. -/
@[simp]
theorem homogeneousEnd_of (d : ι) (χ : ∀ n, V n →ₗ[R] V (n + d)) (n : ι) (v : V n) :
    homogeneousEnd d χ (of V n v) = of V (n + d) (χ n v) :=
  toModule_lof R n v

/-- The endomorphism of $\bigoplus_n V_n$ with components $\chi_n \colon V_n \to V_{n+d}$ sends an
element $v$ of $V_n$ to $\chi_n(v)$ in $V_{n+d}$. -/
@[simp]
theorem homogeneousEnd_lof (d : ι) (χ : ∀ n, V n →ₗ[R] V (n + d)) (n : ι) (v : V n) :
    homogeneousEnd d χ (lof R ι V n v) = lof R ι V (n + d) (χ n v) :=
  toModule_lof R n v

/-- The endomorphism of $\bigoplus_n V_n$ with components $\chi_n \colon V_n \to V_{n+d}$,
restricted to the summand $V_n$, is $\chi_n$ followed by the inclusion of $V_{n+d}$. -/
theorem homogeneousEnd_comp_lof (d : ι) (χ : ∀ n, V n →ₗ[R] V (n + d)) (n : ι) :
    homogeneousEnd d χ ∘ₗ lof R ι V n = lof R ι V (n + d) ∘ₗ χ n :=
  LinearMap.ext <| homogeneousEnd_of d χ n

/-- The endomorphism of $\bigoplus_n V_n$ of degree $d$ with given components is additive in the
components. -/
theorem homogeneousEnd_add (d : ι) (χ ψ : ∀ n, V n →ₗ[R] V (n + d)) :
    homogeneousEnd d (χ + ψ) = homogeneousEnd d χ + homogeneousEnd d ψ :=
  linearMap_ext R fun n ↦ LinearMap.ext fun v ↦ by
    simp [homogeneousEnd_lof]

/-- The endomorphism of $\bigoplus_n V_n$ of degree $d$ whose components are all zero is zero. -/
@[simp]
theorem homogeneousEnd_zero (d : ι) :
    homogeneousEnd d (0 : ∀ n, V n →ₗ[R] V (n + d)) = 0 :=
  linearMap_ext R fun n ↦ LinearMap.ext fun v ↦ by
    simp [homogeneousEnd_lof]

/-- Two homogeneous endomorphisms commute when their components do. -/
theorem commute_homogeneousEnd {ι : Type*} [DecidableEq ι] [AddCommSemigroup ι] {V : ι → Type*}
    [∀ n, AddCommMonoid (V n)] [∀ n, Module R (V n)] (d e : ι)
    (χ : ∀ n, V n →ₗ[R] V (n + d)) (ψ : ∀ n, V n →ₗ[R] V (n + e))
    (h : ∀ n (v : V n),
      of V (n + e + d) (χ (n + e) (ψ n v)) = of V (n + d + e) (ψ (n + d) (χ n v))) :
    Commute (homogeneousEnd d χ) (homogeneousEnd e ψ) :=
  linearMap_ext R fun n ↦ LinearMap.ext fun v ↦ by
    simpa [homogeneousEnd_lof, lof_eq_of] using h n v

/-- Linear maps $V_n \to W_n$ which commute with the components of two homogeneous endomorphisms
commute with these endomorphisms. -/
theorem lmap_homogeneousEnd {W : ι → Type*} [∀ n, AddCommMonoid (W n)]
    [∀ n, Module R (W n)] (d : ι) (χ : ∀ n, V n →ₗ[R] V (n + d)) (ψ : ∀ n, W n →ₗ[R] W (n + d))
    (ρ : ∀ n, V n →ₗ[R] W n) (h : ∀ n v, ρ (n + d) (χ n v) = ψ n (ρ n v)) (v : ⨁ n, V n) :
    lmap ρ (homogeneousEnd d χ v) = homogeneousEnd d ψ (lmap ρ v) := by
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | of n v => rw [homogeneousEnd_of, lmap_of, lmap_of, homogeneousEnd_of, h]

end DirectSum
