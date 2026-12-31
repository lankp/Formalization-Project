/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperCohomologicalDimension/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Irreducible
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.NowhereDense

/-!
# Closed subsets of an irreducible space
-/

@[expose] public noncomputable section

namespace DCAG.EtaleCohomology

/-- A proper closed subset of an irreducible space is nowhere dense. -/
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
