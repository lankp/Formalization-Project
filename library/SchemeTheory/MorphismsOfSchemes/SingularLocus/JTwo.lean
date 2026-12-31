/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Regular

/-!
# J-2 schemes

## Main definitions

* `AlgebraicGeometry.Scheme.IsJ2`: the regular locus of every scheme locally of finite type over `X`
  is open.

## References

* [Stacks Project, Tag 07R3](https://stacks.math.columbia.edu/tag/07R3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- A locally Noetherian scheme `X` is J-2 if the regular locus of every scheme locally of finite
type over `X` is open ([Stacks, Tag 07R3]). -/
@[stacks 07R3] def IsJ2 (X : Scheme.{u}) [IsLocallyNoetherian X] : Prop :=
  ∀ (Y : Scheme.{u}) (f : Y ⟶ X) [LocallyOfFiniteType f], IsOpen (regularLocus Y)

/-- If the regular locus of every scheme locally of finite type over `X` is open, then `X` is J-2.
-/
theorem IsJ2.mk {X : Scheme.{u}} [IsLocallyNoetherian X]
    (h : ∀ (Y : Scheme.{u}) (f : Y ⟶ X) [LocallyOfFiniteType f], IsOpen (regularLocus Y)) :
    IsJ2 X := h

/-- The regular locus of a scheme locally of finite type over a J-2 scheme is open. -/
theorem IsJ2.isOpen_regularLocus {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : IsJ2 X) (f : Y ⟶ X) [LocallyOfFiniteType f] : IsOpen (regularLocus Y) :=
  hX Y f

end AlgebraicGeometry.Scheme
