/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Specialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Topology.Inseparable
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint

/-!
# Dimension along a specialization

The local Krull dimension of a topological space cannot decrease when a point is specialized. On
a scheme locally of finite type over a field more is true: a nontrivial specialization strictly
increases the Krull dimension of the local ring, and the local dimension at a point is the
minimum of the dimensions of the local rings at its closed specializations.

## Main results

* `AlgebraicGeometry.krullDimOfRing_stalk_lt_of_specialization`: the strict dimension inequality
  along a nontrivial specialization.

## Implementation notes

The specialization relation is Mathlib's `Specializes`, written `x ⤳ x'`.

The monotonicity statement is proved for arbitrary topological spaces and arbitrary
specializations: its proof is purely topological and uses neither nontriviality nor the scheme
hypotheses under which the source states it. A locally algebraic `k`-scheme is represented by
its structure morphism to `Spec k`, equipped with Mathlib's `LocallyOfFiniteType` instance, and
the dimension of a local ring is expressed by `ringKrullDim`. The minimum over closed
specializations is written as an infimum indexed by the subtype of closed specializations of the
given point.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A nontrivial specialization on a scheme locally of finite type over a field strictly
increases the Krull dimension of the local ring. -/
@[stacks 0A21 "specialization_stalk_dimension"]
theorem krullDimOfRing_stalk_lt_of_specialization
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x x' : X} (hxx' : x ⤳ x') (hne : x ≠ x') :
    ringKrullDim (X.presheaf.stalk x) < ringKrullDim (X.presheaf.stalk x') := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  have hlt : x' < x := ⟨Scheme.le_iff_specializes.mpr hxx',
    fun hle => hne (hxx'.antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hfin : Order.coheight x < ⊤ := by
    simpa only [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_top, WithBot.coe_lt_coe] using
      (ringKrullDim_lt_top (R := X.presheaf.stalk x))
  exact_mod_cast Order.coheight_strictAnti hlt hfin

end AlgebraicGeometry

end
