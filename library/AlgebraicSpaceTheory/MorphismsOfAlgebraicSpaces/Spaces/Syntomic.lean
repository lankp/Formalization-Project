/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs

/-!
# Syntomic morphisms

## Main definitions

* `AlgebraicGeometry.Space.IsSyntomic`: morphisms that are syntomic on every étale chart ([Stacks,
  Tag 03Z7], (1)).

## References

* [Stacks Project, Tag 03Z7](https://stacks.math.columbia.edu/tag/03Z7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03Z7, (1).** A morphism of algebraic spaces is syntomic if it is syntomic on every
étale chart. -/
@[stacks 03Z7 "part (1): syntomic morphisms"]
abbrev IsSyntomic (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@AlgebraicGeometry.Syntomic.{u} : MorphismProperty Scheme.{u}) f

end AlgebraicGeometry.Space

end
