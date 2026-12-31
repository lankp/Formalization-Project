/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPushforwardAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Functions and ideals on étale charts

## Main definitions

* `AlgebraicGeometry.Space.chartRing`: the ring of functions on an étale chart.
* `AlgebraicGeometry.Space.chartSectionsIdeal`: the ideal of the sections of a sheaf of ideals over
  an étale chart.

## Main results

* `AlgebraicGeometry.Space.relativelyRepresentable_hom_of_isAffineHom`: an affine morphism of
  algebraic spaces is representable.

## References

* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe m u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : AlgebraicSpaces B S hS}

/-- An affine morphism of algebraic spaces is representable. -/
theorem relativelyRepresentable_hom_of_isAffineHom (f : Y ⟶ X)
    (hf : IsAffineHom B S hS f.hom) : yoneda.relativelyRepresentable f.hom :=
  (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS Y.2 X.2 hf).1

/-- The ideal `I(Q)` of `𝒪_Z(Q)`, for a sheaf of ideals `I` of `𝒪_Z` and an étale chart `Q`. -/
abbrev chartSectionsIdeal (Z : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (smallEtaleRingSheaf B S hS Z.1 Z.2)).Submodule)
    (Q : SmallEtale B S hS Z.1) : Ideal (chartRing B S hS Z.1 Z.2 Q) :=
  I.obj (op Q)

end AlgebraicGeometry.Space

end

end
