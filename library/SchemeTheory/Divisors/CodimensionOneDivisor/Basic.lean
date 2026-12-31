/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CodimensionOneDivisor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Lasker
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic

/-!
# The codimension of the closure of a point

On a scheme, the codimension of the closure of a point is its coheight in the specialization order.

## Main results

* `DCAG.AlgebraicGeometry.CodimensionOneDivisor.codimension_closureSingleton_eq_coheight`

## References

* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u w

namespace DCAG.AlgebraicGeometry.CodimensionOneDivisor

/-- The codimension of the closure of a point of a scheme is its coheight in the specialization
order. -/
theorem codimension_closureSingleton_eq_coheight {X : Scheme.{u}} (x : X) :
    codimension (IrreducibleCloseds.closureSingleton x) = Order.coheight x := by
  have h : IrreducibleCloseds.closureSingleton x = irreducibleSetEquivPoints.symm x :=
    IrreducibleCloseds.ext (by
      rw [IrreducibleCloseds.coe_closureSingleton, coe_irreducibleEquivPoints_symm_apply])
  rw [codimension_eq_coheight, h]
  exact Order.coheight_orderIso irreducibleSetEquivPoints.symm x

end DCAG.AlgebraicGeometry.CodimensionOneDivisor

end
