/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Varieties.OneDimensional.SmoothNormalizationPurelyInseparable
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal

/-!
# Smooth is geometrically regular

A scheme locally of finite type over a field is smooth if and only if it is geometrically regular.

## Main results

* `AlgebraicGeometry.smooth_iff_isGeometricallyRegular`: the equivalence.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*, Example 1.2.
* [Stacks Project, Tag 038T](https://stacks.math.columbia.edu/tag/038T)
* [Stacks Project, Tag 038X](https://stacks.math.columbia.edu/tag/038X)
* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
-/

public section

universe u

namespace AlgebraicGeometry

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), geometric regularity: a scheme locally of
finite type over a field is smooth if and only if it is geometrically regular.

Source statement: Consider any regular scheme $Y$ proper over a field $k$ that is not smooth (i.e.
not geometrically regular).

The scheme need not be proper or regular.  Geometrically regular is AxiomMath's
`AlgebraicGeometry.IsGeometricallyRegular` (Stacks 038T): the local rings stay regular after every
finitely generated extension of the field.  The two implications are AxiomMath's
`AlgebraicGeometry.isGeometricallyRegular_of_smooth` (Stacks 056T) and
`AlgebraicGeometry.smooth_of_isGeometricallyRegular` (Stacks 038X). -/
@[paper GL26b "ex:nonperfect_kernels_are_needed" "smooth is geometrically regular"]
theorem smooth_iff_isGeometricallyRegular {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : Smooth f ↔ IsGeometricallyRegular f :=
  ⟨fun _ ↦ isGeometricallyRegular_of_smooth f, smooth_of_isGeometricallyRegular k f⟩

end AlgebraicGeometry
