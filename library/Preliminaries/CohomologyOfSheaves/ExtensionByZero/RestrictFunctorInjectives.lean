/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/LocalCohomologyExcision.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of injective modules to an open subscheme

Restriction of modules to an open subscheme $U$ is the functor $j^*$ right adjoint to extension by
zero, so it preserves injective objects.

## Main results

* `AlgebraicGeometry.Scheme.Modules.restrictFunctor_eq_jStar`: restriction to $U$ is $j^*$.
* `AlgebraicGeometry.Scheme.Modules.instPreservesInjectiveObjectsRestrictFunctor`: restriction to
  $U$ preserves injective objects.

## References

* [Stacks Project, Tag 01E1](https://stacks.math.columbia.edu/tag/01E1)
-/

public section

open CategoryTheory RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (U : X.Opens)

/-- Restriction of modules to an open subscheme is the restriction $j^*$ that is right adjoint to
extension by zero. -/
theorem restrictFunctor_eq_jStar :
    Scheme.Modules.restrictFunctor U.ι =
      ExtensionByZeroModules.jStar (X := X.toRingedSpace.carrier) U
        (structureSheafRing X.toRingedSpace) := by
  unfold restrictFunctor ExtensionByZeroModules.jStar
  congr 1
  ext V : 3
  change (forget₂ CommRingCat RingCat).map (U.ι.appIso V.unop).inv = _
  rw [U.ι_appIso]
  exact (forget₂ CommRingCat RingCat).map_id _

/-- Restriction of modules to an open subscheme preserves injective objects. -/
@[stacks 01E1 "restriction of modules to an open subscheme preserves injective objects"]
instance instPreservesInjectiveObjectsRestrictFunctor :
    (Scheme.Modules.restrictFunctor U.ι).PreservesInjectiveObjects := by
  rw [restrictFunctor_eq_jStar]
  exact ExtensionByZeroModules.preservesInjectiveObjects_jStar U _

end AlgebraicGeometry.Scheme.Modules

end
