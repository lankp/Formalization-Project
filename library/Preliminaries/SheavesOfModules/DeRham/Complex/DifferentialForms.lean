/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Complex/DifferentialForms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk

/-!
# The exterior algebra of a sheaf of modules on a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorAlgebra`: the exterior algebra of a sheaf of modules, as
  a sheaf of graded algebras.
* `AlgebraicGeometry.Scheme.Modules.exteriorPower`: its part `⋀ⁿ F` of degree `n`.
* `AlgebraicGeometry.Scheme.Modules.exteriorGenerator`: the morphism of `F` into the part of degree
  one.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isExteriorAlgebra_exteriorAlgebra`: the universal property of
  the exterior algebra.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace SheafOfModules.GradedAlgebra

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The exterior algebra of a sheaf of modules on a scheme, as a sheaf of graded algebras. -/
noncomputable def exteriorAlgebra {X : Scheme.{u}} (F : X.Modules) :
    SheafOfModules.GradedAlgebra.{u, u} (DCAG.RingedSpace.structureRingSheaf X.toRingedSpace) :=
  (SheafOfModules.algebras _ F).exterior

/-- The exterior power `⋀ⁿ F` of a sheaf of modules on a scheme. -/
noncomputable abbrev exteriorPower {X : Scheme.{u}} (F : X.Modules) (n : ℤ) : X.Modules :=
  (exteriorAlgebra F).piece n

/-- The morphism of a sheaf of modules into the part of degree one of its exterior algebra. -/
noncomputable def exteriorGenerator {X : Scheme.{u}} (F : X.Modules) :
    F ⟶ (exteriorAlgebra F).piece 1 :=
  (SheafOfModules.algebras _ F).exteriorGenerator

/-- The exterior algebra of `F` is initial among the sheaves of graded algebras with a morphism of
`F` into the part of degree one whose values have square zero. -/
theorem isExteriorAlgebra_exteriorAlgebra {X : Scheme.{u}} (F : X.Modules) :
    (exteriorAlgebra F).IsExteriorAlgebra (exteriorGenerator F) :=
  (SheafOfModules.algebras _ F).exterior_isExteriorAlgebra

end AlgebraicGeometry.Scheme.Modules
