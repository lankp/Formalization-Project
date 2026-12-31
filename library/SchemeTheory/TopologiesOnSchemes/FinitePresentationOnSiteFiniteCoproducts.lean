/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteFiniteCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.GeometryBiprod
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.Germ.EtaleLocalCriterion
public import SchemeTheory.Descent.LocalOnSource.Fpqc
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.Descent.SmoothDescent
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Stability

/-!
# Direct sums of modules of finite presentation on a site

## Main results

* `SheafOfModules.IsFinitePresentationOnSite.biprod`: the direct sum of two sheaves of modules of
  finite presentation is of finite presentation.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The direct sum of two sheaves of modules of finite presentation is of finite presentation. -/
theorem IsFinitePresentationOnSite.biprod {M N : SheafOfModules.{w} R} [HasBinaryBiproduct M N]
    (hM : M.IsFinitePresentationOnSite) (hN : N.IsFinitePresentationOnSite) :
    (M ⊞ N).IsFinitePresentationOnSite :=
  (isFinitePresentationOnSite_iff _).2 <| DCAG.SheafOfModules.isFinitePresentation_biprod M N
    ((isFinitePresentationOnSite_iff M).1 hM) ((isFinitePresentationOnSite_iff N).1 hN)

end SheafOfModules

end
