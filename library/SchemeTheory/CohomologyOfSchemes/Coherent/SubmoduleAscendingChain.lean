/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/SubmoduleAscendingChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.AscendingChain
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.SubmoduleKernel

/-!
# The subobject of a submodule

## Main definitions

* `toSubobject`: the subobject of a module on a scheme given by a submodule.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01Y8
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules.Submodule

noncomputable section

variable {X : Scheme.{u}} {F : X.Modules}

/-- The subobject of `F` given by a submodule. -/
noncomputable def toSubobject (N : F.Submodule) : Subobject F :=
  Subobject.mk N.ιModules

end

end AlgebraicGeometry.SheafOfModules.Submodule
