/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison

/-!
# The algebraic spaces of étale charts

## Main definitions

* `AlgebraicGeometry.Space.chartSpace`: the algebraic space represented by an étale chart of `X`.
* `AlgebraicGeometry.Space.chartToSpace`: the structure morphism of an étale chart, as a morphism of
  algebraic spaces.
* `AlgebraicGeometry.Space.chartMap`: the morphism of algebraic spaces represented by a morphism of
  étale charts.

## Main results

* `AlgebraicGeometry.Space.chartMap_comp_chartToSpace`: a morphism of étale charts commutes with the
  structure morphisms to `X`.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The algebraic space represented by an étale chart of `X`. -/
abbrev chartSpace (U : SmallEtale B S hS X.1) : AlgebraicSpaces B S hS :=
  (chartOver B S hS X U).left

/-- The structure morphism of an étale chart, as a morphism of algebraic spaces. -/
abbrev chartToSpace (U : SmallEtale B S hS X.1) : chartSpace B S hS X U ⟶ X :=
  (chartOver B S hS X U).hom

/-- The morphism of algebraic spaces represented by a morphism of étale charts. -/
abbrev chartMap {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    chartSpace B S hS X V ⟶ chartSpace B S hS X U :=
  ((comparisonFunctor B S hS X).map f).hom.left

/-- A morphism of étale charts commutes with the structure morphisms to `X`. -/
theorem chartMap_comp_chartToSpace {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    chartMap B S hS X f ≫ chartToSpace B S hS X U = chartToSpace B S hS X V :=
  Over.w ((comparisonFunctor B S hS X).map f).hom

end AlgebraicGeometry.Space

end
