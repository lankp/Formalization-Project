/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnit
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriek
import Preliminaries.Tags.StacksAttribute

/-!
# The functors `g_!` on modules and on abelian sheaves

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

/-- The morphism from `g_!` of the abelian sheaf of `M` to the abelian sheaf of `g_! M`. -/
@[stacks 0798 "comparison_transformation"]
noncomputable def lowerShriekForgetComparison :
    _root_.SheafOfModules.toSheaf.{w} S ⋙
        F.sheafPullback AddCommGrpCat.{w} J K ⟶
      _root_.SheafOfModules.pullback.{w} phi ⋙ _root_.SheafOfModules.toSheaf.{w} R := by
  let adj := F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K
  let moduleAdj := _root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi
  exact
    { app := fun M ↦
        (adj.homEquiv ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
          ((_root_.SheafOfModules.toSheaf.{w} R).obj
            ((_root_.SheafOfModules.pullback.{w} phi).obj M))).symm
          ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app M))
      naturality := by
        intro M N f
        simp only [Functor.comp_map]
        refine (adj.homEquiv_naturality_left_symm
          (Y := (_root_.SheafOfModules.toSheaf.{w} R).obj
            ((_root_.SheafOfModules.pullback.{w} phi).obj N))
          ((_root_.SheafOfModules.toSheaf.{w} S).map f)
          ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app N))).symm.trans
          (Eq.trans (congrArg (adj.homEquiv _ _).symm ?_)
            (adj.homEquiv_naturality_right_symm
              (X := (_root_.SheafOfModules.toSheaf.{w} S).obj M)
              (Y := (_root_.SheafOfModules.toSheaf.{w} R).obj
                ((_root_.SheafOfModules.pullback.{w} phi).obj M))
              (Y' := (_root_.SheafOfModules.toSheaf.{w} R).obj
                ((_root_.SheafOfModules.pullback.{w} phi).obj N))
              ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app M))
              ((_root_.SheafOfModules.toSheaf.{w} R).map
                ((_root_.SheafOfModules.pullback.{w} phi).map f))))
        exact congrArg (_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.naturality f) }

/-- `lowerShriekForgetComparison` is adjoint to the unit of `g_! ⊣ g⁻¹` for modules. -/
@[stacks 0798 "comparison_transformation"]
theorem lowerShriekForgetComparison_homEquiv (M : _root_.SheafOfModules.{w} S) :
    (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
        ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
        ((_root_.SheafOfModules.toSheaf.{w} R).obj
          ((_root_.SheafOfModules.pullback.{w} phi).obj M))
        ((lowerShriekForgetComparison F phi).app M) =
      (_root_.SheafOfModules.toSheaf.{w} S).map
        ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).unit.app M) := by
  change (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
      ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
      ((_root_.SheafOfModules.toSheaf.{w} R).obj
        ((_root_.SheafOfModules.pullback.{w} phi).obj M))
      (((F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
        ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
        ((_root_.SheafOfModules.toSheaf.{w} R).obj
          ((_root_.SheafOfModules.pullback.{w} phi).obj M))).symm
        ((_root_.SheafOfModules.toSheaf.{w} S).map
          ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).unit.app M))) =
    (_root_.SheafOfModules.toSheaf.{w} S).map
      ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).unit.app M)
  exact Equiv.apply_symm_apply _ _

end DCAG.SheafOfModules

end

@[expose] public section

