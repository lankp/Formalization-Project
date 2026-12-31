/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/TrivialOnOpen0BF3.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit

/-!
# The pullback of a trivial module is trivial

## Main results

* `AlgebraicGeometry.SheafOfModules.isTrivial_modulePullback`: the pullback of a trivial sheaf of
  modules along a morphism of ringed spaces is trivial.
* `AlgebraicGeometry.SheafOfModules.isTrivial_modulePullback_of_comp`: if the pullback of `L` along
  `b` is trivial, then so is the pullback along `a ≫ b`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0BF3](https://stacks.math.columbia.edu/tag/0BF3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- The pullback of a trivial sheaf of modules along a morphism of ringed spaces is trivial. -/
theorem isTrivial_modulePullback {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)
    {L : _root_.SheafOfModules.{u} (structureSheafRing Y)}
    (hL : Nonempty (L ≅ _root_.SheafOfModules.unit (structureSheafRing Y))) :
    Nonempty ((modulePullback h).obj L ≅ _root_.SheafOfModules.unit (structureSheafRing X)) :=
  ⟨(modulePullback h).mapIso hL.some ≪≫
    RingedSpaceModuleAdjunction.modulePullbackUnitIso h⟩

/-- If `c = a ≫ b` and the pullback of `L` along `b` is trivial, then so is the pullback of `L`
along `c`. -/
theorem isTrivial_modulePullback_of_comp {X Y Z : RingedSpace.{u, u}}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) (hc : a ≫ b = c)
    {L : _root_.SheafOfModules.{u} (structureSheafRing Z)}
    (hL : Nonempty ((modulePullback b).obj L ≅ _root_.SheafOfModules.unit (structureSheafRing Y))) :
    Nonempty ((modulePullback c).obj L ≅ _root_.SheafOfModules.unit (structureSheafRing X)) := by
  subst hc
  exact ⟨(RingedSpaceModuleAdjunction.modulePullbackComp a b).app L ≪≫
    (isTrivial_modulePullback a hL).some⟩

end AlgebraicGeometry.SheafOfModules

end
