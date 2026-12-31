/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentPullbackScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Quasicoherent

/-!
# Pullback of a quasi-coherent module along a morphism of schemes

## Main definitions

* `DCAG.Modules.pullbackQcoh`: the pullback functor on quasi-coherent modules.

## Main results

* `DCAG.Modules.isQuasicoherent_pullback`: the pullback of a quasi-coherent module along a morphism
  of schemes is quasi-coherent.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent ([Stacks,
Tag 01BG]). -/
lemma isQuasicoherent_pullback (M : Y.Modules) (hM : M.IsQuasicoherent) :
    ((Scheme.Modules.pullback f).obj M).IsQuasicoherent :=
  @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent
    X.toLocallyRingedSpace.toRingedSpace Y.toLocallyRingedSpace.toRingedSpace
    f.toLRSHom.toShHom M hM

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
instance instIsQuasicoherentPullbackObj (M : Y.Modules) [h : M.IsQuasicoherent] :
    ((Scheme.Modules.pullback f).obj M).IsQuasicoherent :=
  isQuasicoherent_pullback f M h

/-- Pullback along a morphism of schemes, as a functor between the categories of quasi-coherent
modules. -/
noncomputable def pullbackQcoh :
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Scheme.Modules.pullback f)
    fun M ↦ isQuasicoherent_pullback f M.obj M.property

end DCAG.Modules
