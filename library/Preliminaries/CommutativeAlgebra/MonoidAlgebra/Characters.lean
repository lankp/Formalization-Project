/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Subspaces of a monoid algebra stable under rescaling the monomials

A monoid homomorphism `t` from the additive monoid `M` to the multiplicative monoid of a field `k`
gives the automorphism of $k[M]$ that multiplies the monomial of `m` by $t(m)$.  When `M` is a free
abelian group and `k` is infinite, a subspace that is stable under all of these is spanned by the
monomials it contains.

## Main definitions

* `AddMonoidAlgebra.rescale`: the endomorphism of $k[M]$ given by a homomorphism from `M` to `k`.

## Main results

* `AddMonoidAlgebra.exists_monoidHom_ne`: the homomorphisms from `M` to an infinite field separate
  the elements of a free abelian group `M`.
* `AddMonoidAlgebra.single_mem_of_forall_rescale_mem`: a subspace stable under all rescalings
  contains the monomials that occur in its elements.

## Tags

monoid algebra, character, invariant subspace
-/

@[expose] public section

namespace AddMonoidAlgebra

section CommSemiring

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M]

/-- The endomorphism of the algebra $k[M]$ that multiplies the monomial of `m` by $t(m)$, for a
homomorphism `t` from `M` to the multiplicative monoid of `k`. -/
noncomputable def rescale (t : Multiplicative M →* k) :
    AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
  lift k (AddMonoidAlgebra k M) M
    { toFun m := single m.toAdd (t m)
      map_one' := by simp [one_def]
      map_mul' _ _ := by simp [single_mul_single] }

/-- `rescale t` multiplies $a x^m$ by $t(m)$. -/
@[simp]
theorem rescale_single (t : Multiplicative M →* k) (m : M) (a : k) :
    rescale t (single m a) = single m (t (.ofAdd m) * a) := by
  simp [rescale, mul_comm]

/-- `rescale t` multiplies the coefficient of $x^m$ by $t(m)$. -/
@[simp]
theorem coeff_rescale (t : Multiplicative M →* k) (f : AddMonoidAlgebra k M) (m : M) :
    (rescale t f).coeff m = t (.ofAdd m) * f.coeff m := by
  classical
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single n a =>
    obtain rfl | h := eq_or_ne n m
    · simp
    · simp [Finsupp.single_eq_of_ne h.symm]

end CommSemiring

variable {k M : Type*} [Field k] [AddCommGroup M]

/-- The homomorphisms from a free abelian group to the multiplicative monoid of an infinite field
separate the elements of the group. -/
theorem exists_monoidHom_ne [Infinite k] [Module.Free ℤ M] {u v : M} (h : u ≠ v) :
    ∃ t : Multiplicative M →* k, t (.ofAdd u) ≠ t (.ofAdd v) := by
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨i, hi⟩ : ∃ i, b.coord i (u - v) ≠ 0 := by
    by_contra H
    push Not at H
    exact h (sub_eq_zero.1 (b.forall_coord_eq_zero_iff.1 H))
  set n := (b.coord i (u - v)).natAbs
  have hn : 0 < n := Int.natAbs_pos.2 hi
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (Polynomial.nthRootsFinset n (1 : k) ∪ {0})
  simp only [Finset.mem_union, Polynomial.mem_nthRootsFinset hn, Finset.mem_singleton,
    not_or] at hx
  let a := Units.mk0 x hx.2
  refine ⟨(Units.coeHom k).comp ((zpowersHom kˣ a).comp
    (AddMonoidHom.toMultiplicative (b.coord i).toAddMonoidHom)), fun H ↦ hx.1 ?_⟩
  have H' : a ^ b.coord i u = a ^ b.coord i v := by
    exact Units.ext (by simpa [zpowersHom_apply] using H)
  have h1 : a ^ b.coord i (u - v) = 1 := by
    rw [map_sub, zpow_sub, H', mul_inv_cancel]
  suffices h : a ^ n = 1 by simpa [a] using congrArg Units.val h
  obtain h2 | h2 := Int.natAbs_eq (b.coord i (u - v))
  · rw [h2, zpow_natCast] at h1
    exact h1
  · rw [h2, zpow_neg, zpow_natCast, inv_eq_one] at h1
    exact h1

/-- A subspace of $k[M]$ that is stable under all rescalings of the monomials contains the
monomials that occur in its elements, for a free abelian group `M` and an infinite field `k`. -/
theorem single_mem_of_forall_rescale_mem [Infinite k] [Module.Free ℤ M]
    {V : Submodule k (AddMonoidAlgebra k M)}
    (hV : ∀ (t : Multiplicative M →* k), ∀ f ∈ V, rescale t f ∈ V)
    {f : AddMonoidAlgebra k M} (hf : f ∈ V) {m : M} (hm : m ∈ f.coeff.support) :
    single m 1 ∈ V := by
  classical
  by_contra H
  obtain ⟨φ, hφ, hV'⟩ := Submodule.exists_le_ker_of_notMem H
  let ev (m : M) : (Multiplicative M →* k) →* k :=
    { toFun t := t (.ofAdd m), map_one' := rfl, map_mul' _ _ := rfl }
  have hev : Function.Injective ev := fun u v h ↦ by
    by_contra hne
    obtain ⟨t, ht⟩ := exists_monoidHom_ne (k := k) hne
    exact ht (DFunLike.congr_fun h t)
  have hli := (linearIndependent_monoidHom (Multiplicative M →* k) k).comp ev hev
  have h0 : ∑ n ∈ f.coeff.support, (f.coeff n * φ (single n 1)) • (ev n : _ → k) = 0 := by
    funext t
    have h1 : φ (rescale t f) = 0 := hV' (hV t f hf)
    have h2 : rescale t f = ∑ n ∈ f.coeff.support, (t (.ofAdd n) * f.coeff n) • single n 1 := by
      conv_lhs => rw [← sum_coeff_single f]
      simp [Finsupp.sum, map_sum]
    simp only [h2, map_sum, map_smul, smul_eq_mul] at h1
    rw [Finset.sum_apply, Pi.zero_apply, ← h1]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ev, MonoidHom.coe_mk, OneHom.coe_mk]
      ring
  have := linearIndependent_iff'.1 hli _ _ h0 m hm
  exact (mul_ne_zero (Finsupp.mem_support_iff.1 hm) hφ) this

end AddMonoidAlgebra
