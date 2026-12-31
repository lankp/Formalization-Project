/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty

/-!
# Integral algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsIntegralSpace`: a reduced and decent algebraic space with irreducible
  space of points

## References

* [Stacks Project, Tag 0AD4](https://stacks.math.columbia.edu/tag/0AD4)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An algebraic space over `S` is *integral* if it is reduced and decent and its space of points is
irreducible. -/
@[stacks 0AD4]
abbrev IsIntegralSpace : Prop :=
  HasEtaleLocalProperty B S hS F (fun Y : Scheme.{u} ↦ IsReduced Y) ∧
    IsDecentSpace B S hS F ∧ IrreducibleSpace (points B S hS F)

/-- An integral algebraic space is decent. -/
theorem IsIntegralSpace.isDecentSpace (h : IsIntegralSpace B S hS F) :
    IsDecentSpace B S hS F := h.2.1

end AlgebraicGeometry.Space
