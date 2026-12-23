/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DqcFunctors
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedTensorPowersPerfect
import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory

/-!
# Perfect objects are closed under the derived tensor product

On an algebraic space `X`, the derived tensor product of AxiomMath's
`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj` (Stacks 09JB) is
`Spaces.tensorObj` (`tensorObj_eq`, by `rfl`: `Stacks.SheafOfModules.derivedTensorProductFunctor` of
the small étale ringed site is, by `abbrev`, the body of `smallEtaleDerivedTensor`), so perfect
objects of `D(X)` are closed under `⊗^L` (`perf_tensorObj`).  Used for GL26 §5
(`sec:quasi-perfect`).

## Main results

* `tensorObj_eq`: AxiomMath's derived tensor product is `Spaces.tensorObj`.
* `perf_tensorObj`: `E ⊗^L E'` is perfect for `E`, `E'` perfect (Stacks 09JB).

## References

* [Stacks Project, Tag 09JB](https://stacks.math.columbia.edu/tag/09JB)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The tensor product of `AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj` is
`Spaces.tensorObj`. -/
theorem tensorObj_eq (X : AlgebraicSpaces B S hS) (E E' : D B S hS X) :
    (((Stacks.SheafOfModules.derivedTensorProductFunctor
        (smallEtaleRingedSite B S hS X.1 X.2)).obj E).obj E') = tensorObj E E' :=
  rfl

/-- Perfect objects are closed under `⊗^L`, from Stacks 09JB
(`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`). -/
theorem perf_tensorObj {X : AlgebraicSpaces B S hS} {E E' : D B S hS X}
    (hE : Perf X E) (hE' : Perf X E') : Perf X (tensorObj E E') :=
  Space.isPerfect_derivedTensorProductFunctor_obj_obj E E' hE hE'

end RelativeFM.Spaces.QuasiPerfect
