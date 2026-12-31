/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.AffineComplement
public import SchemeTheory.Divisors.WeilDivisor.Defs

/-!
# The reduced divisor on the complement of a dense open subscheme

## Main definitions

* `AlgebraicGeometry.complementCycle`: the sum of the prime divisors that do not meet a given
  nonempty open subscheme of an integral locally Noetherian scheme.

## Main results

* `AlgebraicGeometry.complementCycle_apply_eq_zero_iff`.

## Tags

Weil divisor, complement, boundary
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The prime divisors outside a nonempty open subscheme form a locally finite family. -/
theorem exists_mem_nhds_finite_coheight_eq_one_notMem (U : X.Opens) [Nonempty U] (x : X) :
    ∃ t ∈ nhds x, Set.Finite (t ∩ {p : X | coheight p = 1 ∧ p ∉ U}) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨V, V.isOpen.mem_nhds hxV,
    (finite_setOf_coheight_eq_one_mem_notMem U hV).subset ?_⟩
  rintro p ⟨hpV, hp, hpU⟩
  exact ⟨hp, hpV, hpU⟩

open scoped Classical in
/-- **The reduced divisor on the complement** of a nonempty open subscheme `U`: the coefficient of a
prime divisor is `1` if its generic point is outside `U` and `0` otherwise. -/
noncomputable def complementCycle (U : X.Opens) [Nonempty U] : AlgebraicCycle X ℤ where
  toFun p := if coheight p = 1 ∧ p ∉ U then 1 else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    obtain ⟨t, ht, hfin⟩ := exists_mem_nhds_finite_coheight_eq_one_notMem U x
    refine ⟨t, ht, hfin.subset ?_⟩
    rintro p ⟨hpt, hp⟩
    refine ⟨hpt, by_contra fun h ↦ hp ?_⟩
    exact ite_eq_right h

theorem isWeilDivisor_complementCycle (U : X.Opens) [Nonempty U] :
    (complementCycle U).IsWeilDivisor := by
  classical
  intro p hp
  change (if coheight p = 1 ∧ p ∉ U then (1 : ℤ) else 0) ≠ 0 at hp
  split_ifs at hp with h
  · exact h.1
  · exact absurd rfl hp

theorem complementCycle_apply_of_mem {U : X.Opens} [Nonempty U] {p : X} (hp : p ∈ U) :
    complementCycle U p = 0 := by
  classical
  exact ite_eq_right fun h ↦ h.2 hp

theorem complementCycle_apply_of_notMem {U : X.Opens} [Nonempty U] {p : X} (h : coheight p = 1)
    (hp : p ∉ U) : complementCycle U p = 1 := by
  classical
  exact ite_eq_left ⟨h, hp⟩

end AlgebraicGeometry
