/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import SchemeTheory.ToricSchemes.ConeDepth
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Ext
import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeOverField
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.Dimension
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.MaximalIdeal

/-!
# The local ring of a cone at the vertex

The local ring of $k[S]$ at the vertex is Cohen-Macaulay, for the monoid `S` of the points of a
lattice in a rational cone with vertex: its depth is at least the dimension of the cone, and its
dimension is at most that ([Dan78, 3.1]).

## Main results

* `DCAG.Toric.isMaximalCohenMacaulay_of_vertex`: the local ring at the vertex is Cohen-Macaulay.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, rational cone, Cohen-Macaulay ring
-/

public section

open AddMonoidAlgebra Module CategoryTheory Algebra

namespace DCAG.Toric

universe u v

variable {ι : Type} [Finite ι] {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] {w : ι → Dual ℚ V} {M : AddSubgroup V}

/-- **Theorem 3.4** of [Dan78] at the vertex: let `0` be the only common zero of the forms.  Then
the local ring of $k[S]$ at the prime ideal that contains all $χ^u$ with `u ≠ 0` is Cohen-Macaulay.
-/
theorem isMaximalCohenMacaulay_of_vertex (hw : ∀ v, (∀ i, w i v = 0) → v = 0)
    (hM : ∀ v : V, ∃ n : ℕ, 0 < n ∧ n • v ∈ M) (hw' : ∀ i, ∃ c > 0, ∀ v ∈ M, ∃ z : ℤ, w i v = z * c)
    [Algebra.FiniteType k k[coneMonoid w M]] (p : Ideal k[coneMonoid w M]) [p.IsPrime]
    (hp : ∀ u ≠ 0, (single u 1 : k[coneMonoid w M]) ∈ p) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have := isDomain_addSubmonoid (k := k) (coneMonoid w M)
  have := isMaximal_of_forall_single_mem hp
  have : IsNoetherianRing k[coneMonoid w M] := Algebra.FiniteType.isNoetherianRing k _
  let T : ModuleCat.{max u v} k[coneMonoid w M] := .of _ (k[coneMonoid w M] ⧸ p)
  obtain ⟨J, hJ, hd⟩ := exists_faceDim_le_depth_self (k := k) T hw hM hw' fun u hu x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (p.mul_mem_right x (hp u hu))
  refine Module.IsMaximalCohenMacaulay.of_le_depth_quotient p hd ?_
  rw [(ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg k k[coneMonoid w M]
    (FractionRing k[coneMonoid w M])).2 p (Localization.AtPrime p)]
  have : Algebra.IsAlgebraic k[coneMonoid w M] (FractionRing k[coneMonoid w M]) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors k[coneMonoid w M])
  rw [← trdeg_add_eq k k[coneMonoid w M], trdeg_eq_zero (R := k[coneMonoid w M]), add_zero]
  exact WithBot.coe_le_coe.2 (Cardinal.toENat_le_natCast.2 (trdeg_addSubmonoid_le hJ))

end DCAG.Toric
