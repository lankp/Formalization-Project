/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/IdealSubobject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The structure morphism of a composite

For morphisms `f : W ⟶ V` and `g : V ⟶ Y` of schemes, the morphism of modules `𝒪_Y ⟶ (f ≫ g)_* 𝒪_W`
is the composite of `𝒪_Y ⟶ g_* 𝒪_V` and the direct image of `𝒪_V ⟶ f_* 𝒪_W`.

## Main results

* `DCAG.AmpleCohomologicalCriterion.unitToPushforwardObjUnit_comp`: this composite.

## Tags

structure sheaf, direct image
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AmpleCohomologicalCriterion

variable {X : Scheme.{u}}

/-- The morphism `𝒪_Y ⟶ (f ≫ g)_* 𝒪_W` is `𝒪_Y ⟶ g_* 𝒪_V` followed by the direct image of
`𝒪_V ⟶ f_* 𝒪_W`. -/
theorem unitToPushforwardObjUnit_comp {W V Y : Scheme.{u}} (f : W ⟶ V) (g : V ⟶ Y) :
    SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward g).map
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          (SheafOfModules.unit W.ringCatSheaf) := by
  ext U
  rfl

end DCAG.AmpleCohomologicalCriterion
