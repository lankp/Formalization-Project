/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealOrderIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Quasi-coherent ideal sheaves on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentIdeals`: the ordered type of the quasi-coherent ideal
  sheaves of `𝒪_X`.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The quasi-coherent ideal sheaves of `𝒪_X` on the small étale site of `X`, ordered by inclusion.
-/
abbrev QuasicoherentIdeals (X : AlgebraicSpaces B S hS) :=
  {I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule //
    I.toSheafOfModules.IsQuasicoherentOnSite}

end AlgebraicGeometry.Space

end
