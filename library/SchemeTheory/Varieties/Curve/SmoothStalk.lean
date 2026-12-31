/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/SmoothStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.Smooth.RegularStalk

/-!
# The local rings of a smooth curve are discrete valuation rings

Let `X` be a curve over a field `k` that is smooth over `k`. The local ring of `X` at a closed point
is a regular local ring of dimension one, hence a discrete valuation ring.

## Main results

* `AlgebraicGeometry.IsCurve.isDiscreteValuationRing_stalk_of_isClosed`: the local ring at a closed
  point is a discrete valuation ring.

## References

* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
-/

@[expose] public section

open CategoryTheory Order TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace IsCurve

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] [Smooth f]

/-- The local ring of a smooth curve over a field at a closed point is a discrete valuation ring;
see [Stacks, Tag 0B8Y]. See also [SGA, 7 IX 3.2.1]. -/
theorem isDiscreteValuationRing_stalk_of_isClosed {x : X}
    (hx : IsClosed ({x} : Set X)) : IsDiscreteValuationRing (X.presheaf.stalk x) :=
  ((isDiscreteValuationRing_stalk_tfae_of_isCurve k f hx).out 1 3).mp
    (isRegularLocalRing_stalk_of_smooth_over_field f x)

end IsCurve

end AlgebraicGeometry
