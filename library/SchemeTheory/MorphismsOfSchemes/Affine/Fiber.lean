/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/Fiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Localization.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The residue field of a point as an algebra over the local ring

* `AlgebraicGeometry.Scheme.instAlgebraStalkResidueField`: `κ(y)` is an algebra over `𝒪_{Y,y}`.
-/

@[expose] public noncomputable section

universe u

namespace AlgebraicGeometry

/-- The residue field at `y` as an algebra over the local ring at `y`. -/
instance Scheme.instAlgebraStalkResidueField {Y : Scheme.{u}} (y : Y) :
    Algebra (Y.presheaf.stalk y) (Y.residueField y) :=
  (Y.residue y).hom.toAlgebra

end AlgebraicGeometry
