/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.SheavesOfModules.RingedSpace.Flat

/-!
# Gorenstein morphisms

A morphism with locally Noetherian fibres is Gorenstein at a point if it is flat there and the local
ring of the fibre is Gorenstein.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsGorensteinAt`: Gorenstein at a point of the source.
* `AlgebraicGeometry.Scheme.Hom.IsGorenstein`: Gorenstein at every point of the source.

## References

* [Stacks Project, Tag 0C04](https://stacks.math.columbia.edu/tag/0C04)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism with locally Noetherian fibres is Gorenstein at `x` if it is flat at `x` and the
local ring at `x` of the fibre over `f x` is Gorenstein. -/
@[stacks 0C04 "part (1)"]
public abbrev IsGorensteinAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x : X) : Prop :=
  letI := hf (f x)
  IsFlatAt f.toLRSHom.toShHom x ∧
    Dualizing.IsGorensteinLocalRing
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x))

/-- A morphism with locally Noetherian fibres is Gorenstein if it is so at every point of its
source. -/
@[stacks 0C04 "part (2)"]
public abbrev IsGorenstein {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) : Prop :=
  ∀ x : X, IsGorensteinAt f hf x

end AlgebraicGeometry.Scheme.Hom
