/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/LaurentChartDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality

/-!
# The first exterior power of a module

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorGeneratorIsoSelf`: the isomorphism `ℱ ≅ ⋀¹ ℱ`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The isomorphism `ℱ ≅ ⋀¹ ℱ` for a module on a scheme. -/
def exteriorGeneratorIsoSelf {X : Scheme.{u}} (F : X.Modules) : F ≅ exteriorPower F 1 :=
  (_root_.SheafOfModules.algebras _ F).exteriorGeneratorIso

end AlgebraicGeometry.Scheme.Modules
