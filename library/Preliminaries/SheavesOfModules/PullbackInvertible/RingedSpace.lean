/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackInvertible/RingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic

/-!
# Inverse images of invertible modules

## Main results

* `DCAG.RingedSpace.algebraicGeometryIsInvertible_modulePullback`: the inverse image of an
  invertible module along a morphism of ringed spaces is invertible.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.RingedSpace

variable {X Y : RingedSpace.{u, u}}

/-- The inverse image of an invertible module along a morphism of ringed spaces is invertible. -/
theorem algebraicGeometryIsInvertible_modulePullback (f : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y))
    [hL : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) Y.IsSheaf) L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf)
      ((modulePullback f).obj L) :=
  modulePullback_isInvertible_algebraicGeometry f L hL

end DCAG.RingedSpace

end
