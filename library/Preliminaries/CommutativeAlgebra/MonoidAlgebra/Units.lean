/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The units of a monoid algebra

Over a ring without zero divisors, the units of the monoid algebra of a monoid with two unique sums,
such as a lattice, are the monomials with unit coefficient.

## Main results

* `AddMonoidAlgebra.exists_eq_single_of_isUnit`: a unit is a monomial with unit coefficient.

## Tags

monoid algebra, unit, torus
-/

public section

namespace AddMonoidAlgebra

variable {R M : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R] [AddMonoid M] [TwoUniqueSums M]

/-- Two factors of `1` in $R[M]$ each have exactly one term. -/
private theorem card_support_eq_one_of_mul_eq_one {f g : AddMonoidAlgebra R M} (hfg : f * g = 1)
    (hgf : g * f = 1) : f.coeff.support.card = 1 ∧ g.coeff.support.card = 1 := by
  have h0 {a b : AddMonoidAlgebra R M} (h : a * b = 1) : a.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun ha ↦ one_ne_zero (α := AddMonoidAlgebra R M) ?_
    rw [← h, show a = 0 from coeff_injective ha, zero_mul]
  have hzero {a b : M} (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
      (h : UniqueAdd f.coeff.support g.coeff.support a b) : a + b = 0 := by
    have h1 : (f * g).coeff (a + b) = f.coeff a * g.coeff b := coeff_mul_add_of_uniqueAdd h
    rw [hfg, one_def, coeff_single] at h1
    by_contra hab
    rw [Finsupp.single_eq_of_ne hab, eq_comm] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h1
  have hcard : ¬ 1 < f.coeff.support.card * g.coeff.support.card := fun h ↦ by
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h
    rw [Finset.mem_product] at hp hq
    have h3 := h1 hq.1 hq.2 ((hzero hq.1 hq.2 h2).trans (hzero hp.1 hp.2 h1).symm)
    exact hpq (Prod.ext h3.1.symm h3.2.symm)
  exact mul_eq_one.1 (le_antisymm (not_lt.1 hcard) (Nat.mul_pos (h0 hfg).card_pos
    (h0 hgf).card_pos))

/-- A unit of $R[M]$ is a monomial whose coefficient is a unit. -/
theorem exists_eq_single_of_isUnit {f : AddMonoidAlgebra R M} (hf : IsUnit f) :
    ∃ (m : M) (r : R), IsUnit r ∧ f = single m r := by
  obtain ⟨g, hfg, hgf⟩ := isUnit_iff_exists.1 hf
  obtain ⟨hfc, hgc⟩ := card_support_eq_one_of_mul_eq_one hfg hgf
  obtain ⟨m, r, hr, hf'⟩ := Finsupp.card_support_eq_one'.1 hfc
  obtain ⟨n, s, -, hg'⟩ := Finsupp.card_support_eq_one'.1 hgc
  obtain rfl : f = single m r := coeff_injective (by rw [hf', coeff_single])
  obtain rfl : g = single n s := coeff_injective (by rw [hg', coeff_single])
  have h2 {a b : M} {x y : R} (h : single a x * single b y = 1) : x * y = 1 := by
    rw [single_mul_single, one_def] at h
    exact ((Finsupp.single_eq_single_iff ..).1 (congrArg coeff h)).elim And.right
      fun h ↦ absurd h.2 one_ne_zero
  exact ⟨m, r, ⟨⟨r, s, h2 hfg, h2 hgf⟩, rfl⟩, rfl⟩

end AddMonoidAlgebra
