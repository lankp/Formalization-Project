/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Meromorphic/TensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import SchemeTheory.LimitsOfSchemes.Invertible

/-!
# The sheaf of total quotient rings as a module

The sheaf `𝒦_X` of total quotient rings of a scheme `X` is a sheaf of `𝒪_X`-modules.

## Main definitions

* `AlgebraicGeometry.totalQuotientSheafAsModule`

## References

* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The sheaf `𝒦_X` of total quotient rings as a sheaf of `𝒪_X`-modules, along `𝒪_X ⟶ 𝒦_X`. -/
def totalQuotientSheafAsModule :
    SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.sheaf) :=
  (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
    (SheafOfModules.unit
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
        X.totalQuotientSheaf))

end AlgebraicGeometry
