/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/PullbackUnitSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# The pullback of a section of the structure sheaf

Let `f : X ⟶ Y` be a morphism of ringed spaces.

## Main results

* `RingedSpaceModuleAdjunction.pullbackObjUnitToUnit_val_app_unit`: the canonical morphism
  `f^* 𝒪_Y ⟶ 𝒪_X` sends the pullback of a section `r` of `𝒪_Y` to `f^♯(r)`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The canonical morphism `f^* 𝒪_Y ⟶ 𝒪_X` sends the pullback of a section `r` of `𝒪_Y` over `V`
to the section `f^♯(r)` over `f⁻¹(V)`. -/
theorem pullbackObjUnitToUnit_val_app_unit (V : Opens Y.carrier)
    (r : (structureSheafRing Y).obj.obj (op V)) :
    (SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)).val.app
        (op ((opensMap f).obj V))
        (((modulePullbackPushforwardAdjunction f).unit.app
          (SheafOfModules.unit (structureSheafRing Y))).val.app (op V) r) =
      (structureSheafHom f).hom.app (op V) r := by
  have h := (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).homEquiv_unit
    (f := SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f))
  rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit] at h
  exact (congrArg (fun g ↦ g.val.app (op V) r) h).symm

end RingedSpaceModuleAdjunction
