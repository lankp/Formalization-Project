/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SimplicialSpaces/EtaleSubsites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# The algebraic space represented by a scheme

## Main definitions

* `AlgebraicGeometry.Space.representedSpace`: the algebraic space represented by a scheme of the big
  fppf site over $S$.

## References

* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space represented by a scheme of the big fppf site over $S$. It is an
abbreviation, since the underlying presheaf is meant to be seen. -/
abbrev representedSpace (W : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩

end AlgebraicGeometry.Space
