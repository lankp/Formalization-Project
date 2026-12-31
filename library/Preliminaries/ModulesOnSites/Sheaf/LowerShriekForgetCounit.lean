/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekForgetCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForget

/-!
# The functors `g_!` on modules and on abelian sheaves, and the counits

## References

* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
-/

@[expose] public section

open CategoryTheory

universe u w u₁ u₂ v₁ v₂

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : Functor C D) [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (phi : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(_root_.SheafOfModules.pushforward.{w} phi).IsRightAdjoint]
  [(F.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]

/-- The morphism from `g_!` of abelian sheaves to `g_!` of modules respects the counits. -/
@[stacks 0798 "the comparison on counits"]
theorem lowerShriekForgetComparison_app_comp_counit (N : _root_.SheafOfModules.{w} R) :
    (lowerShriekForgetComparison F phi).app
          ((_root_.SheafOfModules.pushforward.{w} phi).obj N) ≫
        (_root_.SheafOfModules.toSheaf.{w} R).map
          ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).counit.app N) =
      (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).counit.app
        ((_root_.SheafOfModules.toSheaf.{w} R).obj N) := by
  let adj := F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K
  let moduleAdj := _root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi
  have htri : (_root_.SheafOfModules.toSheaf.{w} S).map
        (moduleAdj.unit.app ((_root_.SheafOfModules.pushforward.{w} phi).obj N)) ≫
      (_root_.SheafOfModules.toSheaf.{w} S).map
        ((_root_.SheafOfModules.pushforward.{w} phi).map (moduleAdj.counit.app N)) = 𝟙 _ := by
    rw [← Functor.map_comp, moduleAdj.right_triangle_components]
    exact CategoryTheory.Functor.map_id _ _
  have hR : adj.homEquiv _ _ (adj.counit.app ((_root_.SheafOfModules.toSheaf.{w} R).obj N)) =
      𝟙 _ := by
    rw [Adjunction.homEquiv_unit]
    exact adj.right_triangle_components _
  apply (adj.homEquiv _ _).injective
  refine Eq.trans ?_ hR.symm
  refine (adj.homEquiv_naturality_right _ _).trans ?_
  exact (congrArg (fun k ↦ k ≫ (F.sheafPushforwardContinuous AddCommGrpCat.{w} J K).map
    ((_root_.SheafOfModules.toSheaf.{w} R).map (moduleAdj.counit.app N)))
      (lowerShriekForgetComparison_homEquiv F phi _)).trans htri

end DCAG.SheafOfModules
