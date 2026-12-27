/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.GenericPoints
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.AlgebraicGeometry.GenericPointGluing.GenericPoints
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

/-!
# The points of codimension at most one of a normal scheme

The codimension of a point is `Order.coheight` for the specialization order.

## Main results

* `AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_of_coheight_le_one`: the local rings at these
  points are regular.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 031O.
-/

public section

open Order

universe u

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}}

/-- A generic point has codimension zero. -/
theorem coheight_eq_zero_of_mem_genericPoints {η : W} (hη : η ∈ genericPoints W) :
    coheight η = 0 :=
  coheight_eq_zero.2 ((mem_genericPoints_iff_isMax _ _).1 hη)

/-- A generic point has codimension at most one. -/
theorem coheight_le_one_of_mem_genericPoints {η : W} (hη : η ∈ genericPoints W) :
    coheight η ≤ 1 :=
  (coheight_eq_zero_of_mem_genericPoints hη).trans_le zero_le_one

variable [IsNormal W] [IsLocallyNoetherian W]

/-- A generic point is the generic point of its component. -/
@[simp]
theorem componentGenericPoint_coe (η : genericPoints W) : W.componentGenericPoint η.1 = η :=
  (eq_componentGenericPoint specializes_rfl).symm

/-- The local rings of a normal locally Noetherian scheme at the points of codimension at most one
are regular: they are fields or discrete valuation rings. -/
theorem isRegularLocalRing_stalk_of_coheight_le_one {x : W} (hx : coheight x ≤ 1) :
    IsRegularLocalRing (W.presheaf.stalk x) := by
  rcases eq_or_ne (coheight x) 0 with h0 | h0
  · have hx' := (mem_genericPoints_iff_isMax _ _).2 (coheight_eq_zero.1 h0)
    let : Field (W.presheaf.stalk x) := (isField_stalk_of_mem_genericPoints hx').toField
    infer_instance
  · have := isDiscreteValuationRing_stalk_of_coheight_eq_one
      (le_antisymm hx (Order.one_le_iff_ne_zero.2 h0))
    infer_instance

end AlgebraicGeometry.Scheme
