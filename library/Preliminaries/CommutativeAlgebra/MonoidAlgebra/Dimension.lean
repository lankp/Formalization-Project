/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Algebraic.Integral

/-!
# The transcendence degree of the ring of a monoid in a rational vector space

## Main results

* `AddMonoidAlgebra.isDomain_addSubmonoid`: the ring $k[S]$ of a monoid `S` in a rational vector
  space is a domain.
* `AddMonoidAlgebra.trdeg_addSubmonoid_le`: its transcendence degree is at most the dimension of a
  subspace that contains `S`.

## Tags

monoid algebra, transcendence degree
-/

public section

open Module

namespace AddMonoidAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module ℚ V] (S : AddSubmonoid V)

/-- The ring of a monoid in a rational vector space is a domain. -/
theorem isDomain_addSubmonoid : IsDomain k[S] :=
  have := NoZeroDivisors.to_isDomain k[V]
  Function.Injective.isDomain (mapDomainRingHom k S.subtype)
    (mapDomain_injective Subtype.val_injective)

variable {S}

/-- A multiple of an element of the span of a set is a difference of sums of elements of the set. -/
theorem _root_.Submodule.exists_nsmul_add_eq_of_mem_span {s : Set V} {v : V}
    (hv : v ∈ Submodule.span ℚ s) :
    ∃ n : ℕ, 0 < n ∧ ∃ a ∈ AddSubmonoid.closure s, ∃ b ∈ AddSubmonoid.closure s, n • v + a = b := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨1, one_pos, 0, zero_mem _, v, AddSubmonoid.subset_closure hv, by simp⟩
  | zero => exact ⟨1, one_pos, 0, zero_mem _, 0, zero_mem _, by simp⟩
  | add v v' _ _ h h' =>
    obtain ⟨n, hn, a, ha, b, hb, h⟩ := h
    obtain ⟨n', hn', a', ha', b', hb', h'⟩ := h'
    refine ⟨n * n', Nat.mul_pos hn hn', n' • a + n • a', add_mem (nsmul_mem ha _) (nsmul_mem ha' _),
      n' • b + n • b', add_mem (nsmul_mem hb _) (nsmul_mem hb' _), ?_⟩
    rw [← h, ← h']
    module
  | smul q v _ h =>
    obtain ⟨n, hn, a, ha, b, hb, h⟩ := h
    have hq : ((q.den : ℚ)) * q = q.num := Rat.den_mul_eq_num q
    have h1 : (q.den * n : ℕ) • q • v = q.num • (n • v) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        smul_smul, smul_smul, ← hq]
      push_cast
      ring_nf
    obtain ⟨m, hm | hm⟩ := q.num.eq_nat_or_neg
    · refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, m • a, nsmul_mem ha _, m • b, nsmul_mem hb _, ?_⟩
      rw [h1, hm, ← h, natCast_zsmul, smul_add]
    · refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, m • b, nsmul_mem hb _, m • a, nsmul_mem ha _, ?_⟩
      rw [h1, hm, ← h, neg_smul, natCast_zsmul, smul_add, neg_add_cancel_left]

/-- Every monomial of $k[S]$ is algebraic over a subalgebra that contains the monomials with
exponents in a generating set of the span of `S`. -/
private theorem isAlgebraic_single {b : Set V} (hbS : b ⊆ S) {R : Subalgebra k k[S]}
    (hR : ∀ x : b, (single ⟨x, hbS x.2⟩ 1 : k[S]) ∈ R) {u : S} (hu : (u : V) ∈ Submodule.span ℚ b) :
    IsAlgebraic R (single u 1 : k[S]) := by
  have hR' {a : V} (ha : a ∈ AddSubmonoid.closure b) :
      ∃ ha' : a ∈ S, (single ⟨a, ha'⟩ 1 : k[S]) ∈ R := by
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx => exact ⟨hbS hx, hR ⟨x, hx⟩⟩
    | zero => exact ⟨zero_mem S, one_mem R⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hy, hy'⟩ := hy
      exact ⟨add_mem hx hy, by simpa [single_mul_single] using mul_mem hx' hy'⟩
  obtain ⟨n, hn, x, hx, y, hy, h⟩ := Submodule.exists_nsmul_add_eq_of_mem_span hu
  obtain ⟨hxS, hx'⟩ := hR' hx
  obtain ⟨hyS, hy'⟩ := hR' hy
  refine ⟨.C ⟨_, hx'⟩ * .X ^ n - .C ⟨_, hy'⟩, fun h0 ↦ ?_, ?_⟩
  · have h1 := congrArg (Polynomial.coeff · n) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
      Polynomial.coeff_C, hn.ne', ite_false, sub_zero, Polynomial.coeff_zero] at h1
    simpa using congrArg Subtype.val h1
  · have h2 : (⟨x, hxS⟩ : S) + n • u = ⟨y, hyS⟩ := Subtype.ext (by simp [← h, add_comm])
    simp [single_pow, single_mul_single, h2]

/-- The transcendence degree of $k[S]$ is at most the dimension of a subspace that contains `S`. -/
theorem trdeg_addSubmonoid_le {F : Submodule ℚ V} [FiniteDimensional ℚ F]
    (hS : ∀ u ∈ S, u ∈ F) :
    Algebra.trdeg k k[S] ≤ finrank ℚ F := by
  have := isDomain_addSubmonoid (k := k) S
  obtain ⟨b, hbS, hb, hli⟩ := exists_linearIndependent ℚ (S : Set V)
  have hbF : Cardinal.mk b ≤ finrank ℚ F := by
    have h1 : LinearIndependent ℚ fun x : b ↦ (⟨x, hS _ (hbS x.2)⟩ : F) :=
      LinearIndependent.of_comp F.subtype hli
    rw [finrank_eq_rank]
    exact h1.cardinal_le_rank
  let f : b → k[S] := fun x ↦ single ⟨x, hbS x.2⟩ 1
  let R := Algebra.adjoin k (Set.range f)
  have : Algebra.IsAlgebraic R k[S] := by
    refine ⟨fun a ↦ ?_⟩
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact isAlgebraic_zero
    | add a b ha hb => exact ha.add hb
    | single u c =>
      have h1 : (single u c : k[S]) = algebraMap R k[S] (algebraMap k R c) * single u 1 := by
        rw [← IsScalarTower.algebraMap_apply]
        simp [single_mul_single]
      rw [h1]
      exact (isAlgebraic_algebraMap _).mul (isAlgebraic_single hbS
        (fun x ↦ Algebra.subset_adjoin (Set.mem_range_self x)) (hb ▸ Submodule.subset_span u.2))
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range f)).trans ?_
  have h1 := Cardinal.mk_range_le_lift (f := f)
  rw [← Cardinal.lift_le, Cardinal.lift_natCast]
  exact h1.trans ((Cardinal.lift_le.2 hbF).trans_eq (Cardinal.lift_natCast _))

end AddMonoidAlgebra
