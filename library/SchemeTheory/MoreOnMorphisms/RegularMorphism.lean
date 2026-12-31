/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/RegularMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Varieties.Geometrically.Regular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular morphisms

A morphism is regular at a point if it is flat there and its fibre is geometrically regular at the
corresponding point.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsRegularAt`: regular at a point of the source.
* `AlgebraicGeometry.Scheme.Hom.IsRegular`: regular at every point of the source.

## References

* [Stacks Project, Tag 07R7](https://stacks.math.columbia.edu/tag/07R7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism is regular at `x` if it is flat at `x` and its fibre over `f x` is geometrically
regular at `x`. -/
@[stacks 07R7 "part (1)", ega "IV 6.8.1"]
public abbrev IsRegularAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  IsFlatAt f.toLRSHom.toShHom x ∧
    IsGeometricallyRegularAt (f.fiberToSpecResidueField (f x)) (f.asFiber x)

/-- A morphism is regular if it is regular at every point of its source. -/
@[stacks 07R7 "part (2)", ega "IV 6.8.1"]
public abbrev IsRegular {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop := ∀ x : X, IsRegularAt f x

end AlgebraicGeometry.Scheme.Hom
