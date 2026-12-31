/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso

/-!
# The inverse image of an invertible module is invertible

## Main results

* `DCAG.RingedSpace.modulePullback_isInvertible`: the inverse image of an invertible module along a
  morphism of ringed spaces is invertible.
* `DCAG.RingedSpace.modulePullback_isInvertible_algebraicGeometry`: the statement of
  `modulePullback_isInvertible` for `DCAG.SheafOfModules.IsInvertible`.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.RingedSpace

open RingedSpaceModuleAdjunction

/-- The inverse image of an invertible module along a morphism of ringed spaces is invertible. -/
@[stacks 0B8L, instance]
theorem modulePullback_isInvertible {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y))
    [DCAG.SheafOfModules.IsInvertible Y.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) Y.IsSheaf) L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf)
      ((modulePullback f).obj L) := by
  let hX := Presheaf.isSheaf_comp_of_isSheaf
    (Opens.grothendieckTopology X.carrier) X.presheaf
    (forget₂ CommRingCat RingCat) X.IsSheaf
  apply (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (hO := hX) ((modulePullback f).obj L)).mpr
  let hY := Presheaf.isSheaf_comp_of_isSheaf
    (Opens.grothendieckTopology Y.carrier) Y.presheaf
    (forget₂ CommRingCat RingCat) Y.IsSheaf
  obtain ⟨N, ⟨e⟩⟩ :=
    (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit (hO := hY) L).mp inferInstance
  let : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f
  have : (opensMap f).Final := final_of_representablyFlat _
  have e₂ : (modulePullback f).obj
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
        ⟨Y.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ Y.presheaf
          (forget₂ CommRingCat RingCat) hY⟩).obj L).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) hX⟩).obj ((modulePullback f).obj L)).obj
        ((modulePullback f).obj N) :=
    (comparisonBifunctorIso f).app (L, N)
  let e₃ := asIso (SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f))
  exact ⟨(modulePullback f).obj N, ⟨e₂.symm ≪≫ (modulePullback f).mapIso e ≪≫ e₃⟩⟩

/-- The statement of `modulePullback_isInvertible` for
`DCAG.SheafOfModules.IsInvertible`. -/
theorem modulePullback_isInvertible_algebraicGeometry {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y))
    (h : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) Y.IsSheaf) L) :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf)
      ((modulePullback f).obj L) :=
  have : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) Y.IsSheaf) L := h
  modulePullback_isInvertible f L

end DCAG.RingedSpace

end
