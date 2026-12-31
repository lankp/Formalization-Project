/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Preliminaries.ModulesOnSites.RingedToposHom

/-!
# Open subspaces as objects of the site of étale algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.SpacesEtale.underlying`: the algebraic space of an object of the site.
* `AlgebraicGeometry.Space.SpacesEtale.openSubspaceObject`,
  `AlgebraicGeometry.Space.SpacesEtale.openSubspaceInclusion`: an open subspace of an algebraic
  space étale over `X`, as an object of the site, and its inclusion.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

namespace SpacesEtale

/-- The algebraic space of an object of the site of algebraic spaces étale over `X`. -/
abbrev underlying (U : SpacesEtale B S hS X) : AlgebraicSpaces B S hS :=
  (toSpaces B S hS X).obj U

/-- An open subspace of an algebraic space `U` étale over `X`, as an object of the site. -/
def openSubspaceObject (U : SpacesEtale B S hS X)
    (W : {W : Subfunctor (underlying B S hS X U).1 // IsOpenSubspace B S hS W}) :
    SpacesEtale B S hS X :=
  ⟨Over.mk ((ObjectProperty.homMk W.1.ι :
      (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) ⟶ underlying B S hS X U) ≫ U.1.hom),
    isEtale_comp B S hS
      (isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS W.2.2))
      U.property⟩

/-- The inclusion of an open subspace of `U` as a morphism of the site. -/
def openSubspaceInclusion (U : SpacesEtale B S hS X)
    (W : {W : Subfunctor (underlying B S hS X U).1 // IsOpenSubspace B S hS W}) :
    openSubspaceObject B S hS X U W ⟶ U :=
  ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk W.1.ι) rfl)

end SpacesEtale

end AlgebraicGeometry.Space
