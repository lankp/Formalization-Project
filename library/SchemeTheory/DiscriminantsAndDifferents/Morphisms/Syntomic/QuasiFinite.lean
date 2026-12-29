/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Jacobson.Artinian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberCriterion
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Preliminaries.CommutativeAlgebra.Syntomic.SyntomicAt

/-!
# Locally quasi-finite syntomic morphisms

A locally quasi-finite morphism of schemes is syntomic exactly when it is flat and a local
complete intersection morphism; exactly when it is flat, locally of finite presentation and all
of its fibres are local complete intersections over the residue fields of their base points; and
exactly when near every point of its source it is given by a *square* relative global complete
intersection, a presentation `B = A[x_1, …, x_n]/(f_1, …, f_n)` with as many relations as
variables.

## References

* [Stacks Project, Tag 0BWE](https://stacks.math.columbia.edu/tag/0BWE)
* [Stacks Project, Tag 069K](https://stacks.math.columbia.edu/tag/069K)
* [Stacks Project, Tag 00SY](https://stacks.math.columbia.edu/tag/00SY)
* [Stacks Project, Tag 00SW](https://stacks.math.columbia.edu/tag/00SW)
* [Stacks Project, Tag 00SP](https://stacks.math.columbia.edu/tag/00SP)
* [Stacks Project, Tag 01UF](https://stacks.math.columbia.edu/tag/01UF)
* [Stacks Project, Tag 01UI](https://stacks.math.columbia.edu/tag/01UI)
* [Stacks Project, Tag 01UK](https://stacks.math.columbia.edu/tag/01UK)
* [Stacks Project, Tag 01UL](https://stacks.math.columbia.edu/tag/01UL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Square presentations of quasi-finite algebras -/

namespace AlgebraicGeometry

/-! ### The individual implications -/

/-- Every fibre of a syntomic morphism is a local complete intersection over the residue field of
its base point. -/
theorem isLocalCompleteIntersectionOverField_fiber_of_syntomic {Y X : Scheme.{u}} {f : Y ⟶ X}
    (hf : Syntomic f) (x : X) :
    IsLocalCompleteIntersectionOverField (f.fiberToSpecResidueField x) :=
  syntomic_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) hf

end AlgebraicGeometry

end
