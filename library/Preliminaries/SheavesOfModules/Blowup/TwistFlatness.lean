/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwistFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Flat.Stalk

/-!
# Invertible sheaves of modules are flat

## Main results

* `DCAG.SheafOfModules.isFlat_of_isInvertible`: an invertible sheaf of modules on a ringed space is
  flat.

## References

* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

/-- An invertible sheaf of modules on a ringed space is flat. -/
theorem isFlat_of_isInvertible {X : AlgebraicGeometry.RingedSpace.{u, u}}
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    (hL : IsInvertible X.presheaf (structureSheafRing X).property L) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) L := by
  refine (AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat
    (X := X.carrier) (O := X.sheaf) L).2 fun x ↦ ?_
  have := hL
  have hflat : @Module.Flat _ _ _ _ (TensorStalkRingedSpace.stalkModule X L.val x) :=
    have := module_invertible_grpStalk X L x
    inferInstance
  rw [stalkModule_eq X L.val x] at hflat
  exact hflat

end DCAG.SheafOfModules

end
