/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ClopenDecomposition/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Decompositions of a scheme into open and closed pieces

## Main definitions

* `DCAG.Chow.IsClopenDecomposition`: a decomposition of a scheme into open and closed subschemes: a
  family of open subschemes which is pairwise disjoint and covers the scheme.

## Main results

* `DCAG.Chow.IsClopenDecomposition.exists_mem`: every point of the scheme lies in some piece.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u v

namespace DCAG.Chow

variable {X : Scheme.{u}} {I : Type v} {U : I → X.Opens}

/-- A decomposition of a scheme into open and closed subschemes: a family of open subschemes which
is pairwise disjoint and covers the scheme. -/
structure IsClopenDecomposition {X : Scheme.{u}} {I : Type v} (U : I → X.Opens) : Prop where
  /-- Distinct pieces are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  /-- The pieces cover the scheme. -/
  iSup_eq_top : ⨆ i, U i = ⊤

namespace IsClopenDecomposition

/-- Every point of the scheme lies in some piece. -/
theorem exists_mem (h : IsClopenDecomposition U) (x : X) : ∃ i, x ∈ U i :=
  Opens.mem_iSup.1 (h.iSup_eq_top ▸ trivial)

end IsClopenDecomposition

end DCAG.Chow
