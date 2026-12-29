/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Preliminaries.Tags.Attribute

/-!
# The action of the roots of unity on a Kummer algebra

Let `K` be a field, $x \in K$ nonzero and $L = K[t]/(t^w - x)$.  The `w`-th roots of unity of `K`
act on `L` by $\sigma_\theta(t) = \theta t$; this is Mathlib's `autAdjoinRootXPowSubC`.  The
polynomial $t^w - x$ is not assumed irreducible.

## Main results

* `AdjoinRoot.isUnit_root_X_pow_sub_C`: the class of `t` is a unit.
* `AdjoinRoot.isReduced_and_finite_X_pow_sub_C`: `L` is reduced and finite over `K` if `w` is not
  zero in `K`.
* `AdjoinRoot.autAdjoinRootXPowSubC_eq_smul_iff`: the eigenspaces of a generator.
* `AdjoinRoot.forall_autAdjoinRootXPowSubC_eq_iff`: the ring of invariants is `K`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Setup 9.35.

## Tags

Kummer theory, roots of unity, invariants
-/

public section

open Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {w : ℕ} {x : K}

/-- The class of `t` in $L = K[t]/(t^w - x)$ is a unit if `x` is not zero. -/
theorem isUnit_root_X_pow_sub_C (hw : w ≠ 0) (hx : x ≠ 0) : IsUnit (root (X ^ w - C x)) := by
  rw [← isUnit_pow_iff hw, root_X_pow_sub_C_pow]
  exact (IsUnit.mk0 x hx).map (of _)

/-- **Setup 9.35** (`setup:cyclic`), the ring `L`.

Source statement: "Set $L := K[t]/(t^w - x)$. As $t^w - x$ is prime to its derivative, $L$ is a
finite product of finite field extensions of $K$."

A finite `K`-algebra is a finite product of finite field extensions if and only if it is reduced. -/
@[paper Lan26m "setup:cyclic" "(the ring L)"]
theorem isReduced_and_finite_X_pow_sub_C (hw : (w : K) ≠ 0) (hx : x ≠ 0) :
    IsReduced (AdjoinRoot (X ^ w - C x)) ∧ Module.Finite K (AdjoinRoot (X ^ w - C x)) :=
  ⟨(Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_iff_span_singleton.1
      (separable_X_pow_sub_C x hw hx).squarefree.isRadical),
    (monic_X_pow_sub_C x (by rintro rfl; simp at hw)).finite_adjoinRoot⟩

/-- The coordinates of $\sigma_\theta(f)$ in the basis $1, t, \dots, t^{w-1}$ are those of `f`
multiplied with the powers of $\theta$. -/
private theorem repr_autAdjoinRootXPowSubC (hw : (X ^ w - C x).Monic) (θ : rootsOfUnity w K)
    (f : AdjoinRoot (X ^ w - C x)) (i : Fin (powerBasis' hw).dim) :
    (powerBasis' hw).basis.repr (autAdjoinRootXPowSubC w x θ f) i =
      ((θ : Kˣ) : K) ^ (i : ℕ) * (powerBasis' hw).basis.repr f i := by
  let b := (powerBasis' hw).basis
  suffices h : (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ
      (autAdjoinRootXPowSubC w x θ).toLinearMap =
        ((θ : Kˣ) : K) ^ (i : ℕ) • (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) from
    LinearMap.congr_fun h f
  refine b.ext fun k ↦ ?_
  have h1 : autAdjoinRootXPowSubC w x θ (b k) = ((θ : Kˣ) : K) ^ (k : ℕ) • b k := by
    rw [PowerBasis.coe_basis, powerBasis'_gen, map_pow, autAdjoinRootXPowSubC_root, smul_pow]
  by_cases hk : k = i
  · subst hk
    simp [h1]
  · simp [h1, Finsupp.single_eq_of_ne' hk]

/-- **Setup 9.35** (`setup:cyclic`), the eigenspaces.

Source statement: "For $0 \leq j < w$, the subspace $Kt^j$ is the $\zeta^j$-eigenspace of
$\sigma_\zeta$." -/
@[paper Lan26m "setup:cyclic" "(eigenspaces)"]
theorem autAdjoinRootXPowSubC_eq_smul_iff {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ w) {j : ℕ} (hj : j < w)
    (f : AdjoinRoot (X ^ w - C x)) :
    autAdjoinRootXPowSubC w x ⟨ζ, (mem_rootsOfUnity _ _).2 hζ.pow_eq_one⟩ f = (ζ ^ j : K) • f ↔
      ∃ k : K, k • root (X ^ w - C x) ^ j = f := by
  have hw : (X ^ w - C x).Monic := monic_X_pow_sub_C x (by lia)
  let b := (powerBasis' hw).basis
  have hd : (powerBasis' hw).dim = w := natDegree_X_pow_sub_C
  constructor
  · intro h
    refine ⟨b.repr f ⟨j, hj.trans_eq hd.symm⟩, ?_⟩
    have h1 : ∀ i, i ≠ ⟨j, hj.trans_eq hd.symm⟩ → b.repr f i = 0 := fun i hi ↦ by
      have h2 := repr_autAdjoinRootXPowSubC hw ⟨ζ, (mem_rootsOfUnity _ _).2 hζ.pow_eq_one⟩ f i
      rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
      refine (mul_eq_mul_right_iff.1 h2).resolve_left fun h3 ↦ hi (Fin.ext ?_)
      exact (hζ.pow_inj hj (i.2.trans_eq hd) (Units.ext (by simpa using h3))).symm
    conv_rhs => rw [← b.sum_repr f]
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi ↦ by rw [h1 i hi, zero_smul]]
    simp [b]
  · rintro ⟨k, rfl⟩
    rw [map_smul, map_pow, autAdjoinRootXPowSubC_root, smul_pow, smul_comm]

/-- **Setup 9.35** (`setup:cyclic`), the ring of invariants.

Source statement: "Hence, the ring of invariants is $L^{\mu_w} = K$." -/
@[paper Lan26m "setup:cyclic" "(invariants)"]
theorem forall_autAdjoinRootXPowSubC_eq_iff {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ w) (hw : w ≠ 0)
    (f : AdjoinRoot (X ^ w - C x)) :
    (∀ θ, autAdjoinRootXPowSubC w x θ f = f) ↔ ∃ k, algebraMap K _ k = f := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (autAdjoinRootXPowSubC_eq_smul_iff hζ (Nat.pos_of_ne_zero hw) f).1
      (by rw [h, pow_zero, one_smul])
    exact ⟨k, by rw [← hk, pow_zero, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨k, rfl⟩ θ
    exact AlgEquiv.commutes _ k

end AdjoinRoot
