/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/FlatCodimensionZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective

/-!
# Generic points under a flat morphism

* `AlgebraicGeometry.mem_genericPoints_of_flat`: a flat morphism of schemes sends generic points of
  irreducible components to generic points of irreducible components.

## References

* [Stacks Project, Tag 0GMC](https://stacks.math.columbia.edu/tag/0GMC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- **Stacks 0GMC, for schemes.** A flat morphism of schemes sends the generic point of an
irreducible component of its source to the generic point of an irreducible component of its target.
-/
@[stacks 0GMC "representable case"]
public theorem mem_genericPoints_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    {x : X} (hx : x ∈ genericPoints X) : f x ∈ genericPoints Y :=
  genericPoints_map_of_generalizingMap f (Flat.generalizingMap f) hx

end AlgebraicGeometry

end
