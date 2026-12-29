/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ClopenDecomposition/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Decompositions of a scheme into open and closed pieces

A decomposition `X = \coprod_{i \in I} X_i` of a scheme into open and closed subschemes is given
by a family `U : I → X.Opens` which is pairwise disjoint and covers `X`; each piece is then closed,
since its complement is the union of the others. Every point of `X` lies in exactly one piece,
and every nonempty irreducible subset of `X` is contained in exactly one piece.

## Main definitions

* `DCAG.Chow.IsClopenDecomposition` — the predicate that a family of open subschemes is
  pairwise disjoint and covers the scheme.

## References

* [Stacks Project, Tag 0FDZ](https://stacks.math.columbia.edu/tag/0FDZ)
* [Stacks Project, Tag 02UC](https://stacks.math.columbia.edu/tag/02UC)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u v

namespace DCAG.Chow

variable {X : Scheme.{u}} {I : Type v} {U : I → X.Opens}

/-- A decomposition of a scheme into open and closed subschemes: a family of open subschemes which
is pairwise disjoint and covers the scheme. Each piece is then closed as well, by
`DCAG.Chow.IsClopenDecomposition.isClopen`. -/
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

end
