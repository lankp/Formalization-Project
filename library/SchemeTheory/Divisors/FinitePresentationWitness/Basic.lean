/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FinitePresentationWitness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.ReflexiveHull.UnitDual
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.LimitsOfSchemes.Invertible

/-!
# Finite free sheaves of modules on a scheme are of finite presentation

## Main results

* `DCAG.AlgebraicGeometry.FinitePresentationWitness.isFinitePresentation_free`: the free sheaf of
  modules on a finite type is of finite presentation.
* `DCAG.AlgebraicGeometry.FinitePresentationWitness.isFinitePresentation_unit`: the structure sheaf
  is of finite presentation.

## References

* [Stacks Project, Tag 01BN](https://stacks.math.columbia.edu/tag/01BN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.AlgebraicGeometry.FinitePresentationWitness

/-- The free sheaf of modules on a finite type is of finite presentation. -/
instance isFinitePresentation_free (X : Scheme.{u}) (ι : Type u) [Finite ι] :
    (SheafOfModules.free (R := X.ringCatSheaf) ι).IsFinitePresentation :=
  ModuleLimits.isFinitePresentation_free_of_finite X ι

/-- The structure sheaf of a scheme is of finite presentation. -/
instance isFinitePresentation_unit (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
  ModuleLimits.isFinitePresentation_unit X

/-- The dual of the structure sheaf is of finite presentation: it is the structure sheaf, by
`DCAG.AlgebraicGeometry.ReflexiveModules.unitDualIso`, and finite presentation only depends on
the isomorphism class. -/
instance isFinitePresentation_dualSheaf_unitModule (X : Scheme.{u}) :
    (dualSheaf (unitModule X)).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso (unitDualIso X).symm
    (ModuleLimits.isFinitePresentation_unit X)

end DCAG.AlgebraicGeometry.FinitePresentationWitness

end
