/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/Dictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange

/-!
# Ideal sheaves of finite type as modules

## Main results

* `DCAG.FiniteTypeIdealSheaf.isFiniteType_unitSubmodule`: an ideal sheaf of finite type is a module
  of finite type.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {X : Scheme.{u}}

/-- If the ideals of an ideal sheaf over the affine opens are finitely generated, then the ideal
sheaf is of finite type as a submodule of the structure sheaf. -/
theorem isFiniteType_unitSubmodule (I : X.IdealSheafData) (hI : I.IsFiniteType) :
    I.unitSubmodule.toSheafOfModules.IsFiniteType := by
  refine DCAG.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections _
    fun V ↦ (Module.Finite.iff_fg
      (N := I.unitSubmodule.toSubmodule.obj (op V.1))).mpr ?_
  rw [I.unitSubmodule_obj_affine V]
  exact hI V

end DCAG.FiniteTypeIdealSheaf
