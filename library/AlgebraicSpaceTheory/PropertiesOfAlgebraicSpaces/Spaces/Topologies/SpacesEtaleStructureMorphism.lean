/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SpacesEtaleLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The structure morphism of an algebraic space étale over another

## Main definitions

* `AlgebraicGeometry.Space.SpacesEtale.toFinal`: the structure morphism of an algebraic space étale
  over `X`, as a morphism to the final object of the site.

## References

* [Stacks Project, Tag 04LY](https://stacks.math.columbia.edu/tag/04LY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace SpacesEtale

/-- The structure morphism of an algebraic space étale over `X`, as a morphism to the final object
of the site. -/
noncomputable def toFinal {X : AlgebraicSpaces B S hS} (U : SpacesEtale B S hS X) :
    U ⟶ final B S hS X :=
  ObjectProperty.homMk (Over.homMk (V := (final B S hS X).obj) U.obj.hom
    (Category.comp_id _))

/-- The morphism of algebraic spaces underlying `toFinal U` is the structure morphism of `U`. -/
@[simp]
theorem toSpaces_map_toFinal {X : AlgebraicSpaces B S hS} (U : SpacesEtale B S hS X) :
    (toSpaces B S hS X).map (toFinal B S hS U) = U.obj.hom := rfl

end SpacesEtale

end AlgebraicGeometry.Space
