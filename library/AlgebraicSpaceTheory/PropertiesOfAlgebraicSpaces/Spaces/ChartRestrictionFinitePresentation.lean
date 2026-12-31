/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationSiteEquivalence

/-!
# Finite presentation on an étale chart

Let $M$ be a module on an algebraic space $X$ and $U$ an étale chart of $X$. The restriction of $M$
to $U$ can be read on the slice at $U$ of the small étale site of $X$, on the small étale site of
$U$ ([Stacks, Tag 04M0]), or as the pullback along $U \to X$ ([Stacks, Tag 03LU]). Finite
presentation ([Stacks, Tag 03DL]) is the same condition on each.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_chartSmallEtaleRestriction_iff`: for the module on
  the small étale site of $U$.
* `AlgebraicGeometry.Space.isFinitePresentation_etaleModulePullback_chartToSpace_iff`: for the
  pullback along $U \to X$.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-- The restriction of a module $M$ to an étale chart $U$, on the small étale site of $U$, is of
finite presentation if and only if the restriction to the slice of the small étale site of $X$ at
$U$ is. -/
theorem isFinitePresentation_chartSmallEtaleRestriction_iff
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (U : SmallEtale B S hS X.1) :
    (chartSmallEtaleRestriction B S hS X M U).IsFinitePresentation ↔
      (M.over U).IsFinitePresentation := by
  let (V : Over U) : HasSheafify (((SmallEtale.topology B S hS X.1).over U).over V)
      AddCommGrpCat.{u} := AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let (V : SmallEtale B S hS (chartSpace B S hS X U).1) :
      HasSheafify ((SmallEtale.topology B S hS (chartSpace B S hS X U).1).over V)
        AddCommGrpCat.{u} := AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact (@DCAG.SheafOfModules.isFinitePresentation_reindex_iff _ _ _ _
    ((SmallEtale.topology B S hS X.1).over U)
    (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U)
    (isContinuous_chartLocalization_chartSpace B S hS X U)
    ((structureRingSheaf B S hS X).over U)
    inferInstance inferInstance inferInstance inferInstance
    (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U)
    (isDenseSubsite_chartLocalization_chartSpace B S hS X U)
    (M.over U)).symm

/-- The pullback of a module $M$ along an étale chart $W \to X$ is of finite presentation if and
only if the restriction of $M$ to the slice of the small étale site of $X$ at $W$ is. -/
theorem isFinitePresentation_etaleModulePullback_chartToSpace_iff
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (W : SmallEtale B S hS X.1) :
    ((etaleModulePullback B S hS (chartToSpace B S hS X W)
        (isEtale_chartToSpace B S hS X W)).obj M).IsFinitePresentation ↔
      (M.over W).IsFinitePresentation :=
  isFinitePresentation_chartSmallEtaleRestriction_iff B S hS X M W

end AlgebraicGeometry.Space
