/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/Operations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange

/-!
# The zero ideal sheaf is of finite type

## Main results

* `DCAG.FiniteTypeIdealSheaf.isFiniteType_bot`

## References

* [Stacks Project, Tag 05JS](https://stacks.math.columbia.edu/tag/05JS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {X : Scheme.{u}}

/-- The zero ideal sheaf is of finite type. -/
theorem isFiniteType_bot : (⊥ : X.IdealSheafData).IsFiniteType := fun _ ↦ Submodule.fg_bot

end DCAG.FiniteTypeIdealSheaf
