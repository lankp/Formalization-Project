/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperCohomologicalDimension/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.KrullDimension
public import Preliminaries.Topology.Dimension.NowhereDense
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Strict dimension drops for closed subsets, specializations and fibres

This file proves three strict upper bounds on topological Krull dimension:

* a closed subscheme of an irreducible Noetherian scheme which is not all of it has strictly
  smaller dimension;
* a subset of a space all of whose points specialize to a closed point outside the subset has
  strictly smaller dimension than the space;
* the fibres of a dominant morphism `f : X ⟶ P`, locally of finite type, from an irreducible
  quasi-compact Noetherian scheme to a Jacobson scheme with at least two points, have dimension
  strictly smaller than `X`.

## References

* [Stacks Project, Tag 095U](https://stacks.math.columbia.edu/tag/095U)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Topology

universe u

namespace DCAG.EtaleCohomology

/-- In an irreducible space a closed subset which is not everything is nowhere dense. -/
@[ega "0 2.1.1" "partial"]
theorem isNowhereDense_of_isClosed_of_ne_univ {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] {S : Set X} (hS : IsClosed S) (hne : S ≠ Set.univ) :
    IsNowhereDense S := by
  rw [IsNowhereDense, hS.closure_eq]
  by_contra h
  have hdense : Dense (interior S) :=
    isOpen_interior.dense (Set.nonempty_iff_ne_empty.2 h)
  apply hne
  rw [Set.eq_univ_iff_forall]
  intro x
  have : x ∈ closure (interior S) := hdense.closure_eq ▸ Set.mem_univ x
  have := closure_mono interior_subset this
  rwa [hS.closure_eq] at this

end DCAG.EtaleCohomology

end
