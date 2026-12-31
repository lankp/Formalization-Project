/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/SpecialFiberPrincipal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Curve.Defs

/-!
# The structure sheaf is invertible

The structure sheaf of a scheme, as a module over itself, is an invertible module.

## Main results

* `DCAG.Models.isInvertible_unit`: $\mathcal{O}_X$ is an invertible $\mathcal{O}_X$-module.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DCAG.Models

universe u

/-- The structure sheaf $\mathcal{O}_X$ of a scheme is an invertible $\mathcal{O}_X$-module. -/
instance isInvertible_unit (X : Scheme.{u}) :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (SheafOfModules.unit X.ringCatSheaf) :=
  DCAG.SheafOfModules.isInvertible_unit X.sheaf.obj X.ringCatSheaf.property

end DCAG.Models

end
