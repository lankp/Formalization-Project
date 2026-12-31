/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/RepresentabilityTheorem/PerfectDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced; names, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# Shifts on the standard model of the derived category of a scheme

## Main results

* `standard_shiftFunctor_additive`: the shift functors of the standard model of
  `D(𝒪_X)` are additive.
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts
open Opposite

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Representability

variable (X : Scheme.{u})

local notation "Dstd" => @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules)

/-- The shift functors of the standard model of `D(𝒪_X)` are additive. -/
instance standard_shiftFunctor_additive (n : ℤ) : (shiftFunctor Dstd n).Additive :=
  @DerivedCategory.instAdditiveShiftFunctorInt _ _ _ (HasDerivedCategory.standard X.Modules) n

end DCAG.AlgebraicGeometry.DerivedVarieties.Representability
