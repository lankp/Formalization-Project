/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRepresentableBaseChangeComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Composition of morphisms of represented algebraic spaces

## Main results

* `AlgebraicGeometry.Space.representedSpaceMap_comp`: the morphism of algebraic spaces represented
  by a composite of morphisms of schemes is the composite.

## References

* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {T'' T' T : BigFppfOver B S hS} (h : T'' ⟶ T') (g : T' ⟶ T)

/-- The morphism of algebraic spaces represented by a composite of morphisms of schemes is the
composite of the morphisms which they represent. -/
theorem representedSpaceMap_comp :
    representedSpaceMap B S hS h ≫ representedSpaceMap B S hS g =
      representedSpaceMap B S hS (h ≫ g) :=
  ObjectProperty.hom_ext _ (yoneda.map_comp h g).symm

end AlgebraicGeometry.Space
