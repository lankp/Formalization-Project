/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Smooth.Fiber
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange

/-!
# The fibres of a syntomic morphism

## Main results

* `AlgebraicGeometry.isLocalCompleteIntersectionOverField_fiber_of_syntomic`: every fibre of a
  syntomic morphism is a local complete intersection over the residue field of its base point.

## References

* [Stacks Project, Tag 01UF](https://stacks.math.columbia.edu/tag/01UF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Every fibre of a syntomic morphism is a local complete intersection over the residue field of
its base point. -/
theorem isLocalCompleteIntersectionOverField_fiber_of_syntomic {Y X : Scheme.{u}} {f : Y ⟶ X}
    (hf : Syntomic f) (x : X) :
    IsLocalCompleteIntersectionOverField (f.fiberToSpecResidueField x) :=
  syntomic_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) hf

end AlgebraicGeometry
