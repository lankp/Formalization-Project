/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/NormalMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.Varieties.Geometrically.Normal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Normal morphisms

A morphism is normal at a point if it is flat there and its fibre is geometrically normal at the
corresponding point.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsNormalAt`: normal at a point of the source.
* `AlgebraicGeometry.Scheme.Hom.IsNormal`: normal at every point of the source.

## References

* [Stacks Project, Tag 0390](https://stacks.math.columbia.edu/tag/0390)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism is normal at `x` if it is flat at `x` and its fibre over `f x` is geometrically
normal at `x`. -/
@[stacks 0390 "part (1)", ega "IV 6.8.1"]
public abbrev IsNormalAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  IsFlatAt f.toLRSHom.toShHom x ∧
    IsGeometricallyNormalAt (f.fiberToSpecResidueField (f x)) (f.asFiber x)

/-- A morphism is normal if it is normal at every point of its source. -/
@[stacks 0390 "part (2)", ega "IV 6.8.1"]
public abbrev IsNormal {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop := ∀ x : X, IsNormalAt f x

end AlgebraicGeometry.Scheme.Hom
