/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Geometry.RingedSpace.SheafedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The restriction of a ringed space to an open subspace

## Main definitions

* `openSubspace`: the open subspace of a ringed space given by an open subset.

## References

* [Stacks Project, Tag 00A1](https://stacks.math.columbia.edu/tag/00A1)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

/-- The open subspace `(U, 𝒪|_U)` of a ringed space `(X, 𝒪)`. -/
@[stacks 00A1 "(3)",
  ega "0 4.1.2" "special case",
  sga "2 I 1.7" "special case",
  sga "4 IV 14.1" "special case"]
noncomputable def openSubspace
    (X : SheafedSpace CommRingCat) (U : Opens X) :
    SheafedSpace CommRingCat :=
  X.restrict U.isOpenEmbedding
