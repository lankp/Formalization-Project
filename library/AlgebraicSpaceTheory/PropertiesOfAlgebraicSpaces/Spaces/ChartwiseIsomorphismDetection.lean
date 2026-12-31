/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartwiseIsomorphismDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeComparisonBijective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.ChaoticComparisonMorphism
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The sections of an isomorphism of sheaves of modules

## Main results

* `DCAG.SheafOfModules.isIso_val_app_of_isIso_freeModuleUniverse`: an isomorphism of sheaves of
  modules is an isomorphism on the sections over each object, for modules in any universe.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace DCAG.SheafOfModules

/-- An isomorphism of sheaves of modules is an isomorphism on the sections over each object.
`DCAG.SheafOfModules.isIso_val_app_of_isIso` has the modules in the universe of the rings. -/
theorem isIso_val_app_of_isIso_freeModuleUniverse {C : Type*} [Category* C]
    {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : _root_.SheafOfModules.{m} R} (φ : M ⟶ N) [IsIso φ]
    (U : Cᵒᵖ) : IsIso (φ.val.app U) :=
  inferInstanceAs (IsIso ((_root_.SheafOfModules.evaluation R U).map φ))

end DCAG.SheafOfModules
