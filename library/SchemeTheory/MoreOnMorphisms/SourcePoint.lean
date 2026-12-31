/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/SourcePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber

/-!
# The point of a fibre given by a point of the source

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.asFiberAt`: a point `x` with `f x = y`, as a point of the fibre of
  `f` over `y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- A point `x` with `f x = y`, as a point of the fibre of `f` over `y`.  For `h = rfl` this is
`AlgebraicGeometry.Scheme.Hom.asFiber`. -/
def asFiberAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    f.fiber y := h ▸ f.asFiber x

end Scheme.Hom

end AlgebraicGeometry
