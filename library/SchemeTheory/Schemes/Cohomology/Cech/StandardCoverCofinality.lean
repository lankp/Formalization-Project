/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Cech/StandardCoverCofinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing

/-!
# Intersections of basic opens of an affine open

## Main results

* `DCAG.Cohomology.Cech.isAffineOpen_iInf_basicOpen`: a finite intersection of basic opens of
  sections over an affine open is affine.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open DCAG.CategoryTheory.CechComplex

universe v u

namespace DCAG.Cohomology.Cech

variable {X : Scheme.{u}}

/-- A finite intersection of basic opens of sections over an affine open is affine: it is the basic
open of their product. -/
theorem isAffineOpen_iInf_basicOpen {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (g : Fin n → Γ(X, U)) {m : ℕ} (x : Fin (m + 1) → Fin n) :
    IsAffineOpen (⨅ k, X.basicOpen (g (x k))) := by
  rw [← basicOpen_tupleProd]
  exact hU.basicOpen _

end DCAG.Cohomology.Cech
