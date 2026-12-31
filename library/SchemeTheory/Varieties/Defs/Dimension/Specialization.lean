/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Specialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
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
# Dimension of local rings along a specialization

On a scheme locally of finite type over a field, a nontrivial specialization strictly increases the
Krull dimension of the local ring.

## Main results

* `AlgebraicGeometry.krullDimOfRing_stalk_lt_of_specialization`: if `x` specializes to `x' ≠ x`,
  then the local ring at `x` has smaller dimension than the local ring at `x'`.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If `x` specializes to `x' ≠ x` on a scheme locally of finite type over a field, then the local
ring at `x` has smaller Krull dimension than the local ring at `x'`. -/
@[stacks 0A21 "specialization_stalk_dimension"]
theorem krullDimOfRing_stalk_lt_of_specialization
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x x' : X} (hxx' : x ⤳ x') (hne : x ≠ x') :
    ringKrullDim (X.presheaf.stalk x) < ringKrullDim (X.presheaf.stalk x') := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  have hlt : x' < x := ⟨Scheme.le_iff_specializes.mpr hxx',
    fun hle ↦ hne (hxx'.antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hfin : Order.coheight x < ⊤ := by
    simpa only [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_top, WithBot.coe_lt_coe] using
      (ringKrullDim_lt_top (R := X.presheaf.stalk x))
  exact_mod_cast Order.coheight_strictAnti hlt hfin

end AlgebraicGeometry

end
