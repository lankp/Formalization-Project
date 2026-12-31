/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Sites/OverMapComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Restriction of sheaves of modules along a composition
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})

/-- The restriction of sheaves of modules along `f : V ⟶ U` and then along `g : W ⟶ V` is that along
`g ≫ f`. -/
noncomputable def overMapCompIso {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    SheafOfModules.overMap.{w} R f ⋙ SheafOfModules.overMap.{w} R g ≅
      SheafOfModules.overMap.{w} R (g ≫ f) := by
  have : (Over.map g ⋙ Over.map f).IsContinuous (J.over W) (J.over U) :=
    Functor.isContinuous_comp _ _ _ (J.over V) _
  refine SheafOfModules.pushforwardComp _ _ ≪≫ ?_
  refine SheafOfModules.pushforwardCongr₂ _ (Over.mapComp g f) ?_
  ext A : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  have h : ((Functor.sheafPushforwardContinuousNatTrans (Over.mapComp g f).hom RingCat.{w}
      (J.over W) (J.over U)).app (R.over U)).hom.app A = 𝟙 _ := by
    simp; rfl
  exact (h)

end DCAG.SheafOfModules
