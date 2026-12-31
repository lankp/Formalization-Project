/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveDegreeDeterminant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.CurveDegreeTensor.Cohomological
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import Preliminaries.Tags.StacksAttribute

/-!
# The top exterior power of a module of constant rank

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIsoSelf`: the isomorphism `⋀¹ ℰ ≅ ℰ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self`: the top exterior
  power of a module of constant rank has rank one.

## References

* [Stacks Project, Tag 0DJ5](https://stacks.math.columbia.edu/tag/0DJ5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **The top exterior power of a module of constant rank `r` has rank one.** Its rank is
`binom(r, r) = 1` by `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower`.
This is the instance that makes `AlgebraicGeometry.curveDegree` applicable to `⋀ʳ ℰ`. -/
@[sga "6 X 5.1" "special case"]
theorem isFiniteLocallyFreeOfRank_exteriorPower_self {X : Scheme.{u}} (F : X.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (exteriorPower F (r : ℤ)) 1 := by
  simpa only [Nat.choose_self] using isFiniteLocallyFreeOfRank_exteriorPower F r r

/-- **`⋀¹ ℰ ≅ ℰ`** at the scheme-level spelling of the exterior power. This is
`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPowerOneIso` for the package
`SheafOfModules.algebras` that `AlgebraicGeometry.Scheme.Modules.exteriorPower` is defined
from. -/
def exteriorPowerOneIsoSelf {X : Scheme.{u}} (F : X.Modules) :
    exteriorPower F (1 : ℤ) ≅ F :=
  (_root_.SheafOfModules.algebras _ F).exteriorPowerOneIso

end AlgebraicGeometry.Scheme.Modules

end
