/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealAnnihilatorSubsheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Commutativity of the structure sheaf of a ringed site

Sheaves of modules are indexed by a sheaf of rings that need not be commutative.  For the sheaf of
rings under the structure sheaf of a ringed site, commutativity is a statement on sections.

## Main results

* `AlgebraicGeometry.RingedSite.mul_comm_ringSheaf`

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace AlgebraicGeometry

/-- The sections of the structure sheaf of a ringed site commute. -/
theorem RingedSite.mul_comm_ringSheaf (X : RingedSite.{u, v, w}) (U : (X.C)ᵒᵖ)
    (a b : ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).obj.obj U) : a * b = b * a := by
  let _ : CommRing (((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).obj.obj U) :=
    inferInstanceAs (CommRing (X.O.obj.obj U))
  exact mul_comm a b

end AlgebraicGeometry

end
