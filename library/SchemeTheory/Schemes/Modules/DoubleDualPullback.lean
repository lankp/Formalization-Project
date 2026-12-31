/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Modules.DualPullbackComposition

/-!
# The double dual of a pullback

The comparison $c \colon f^*(M^\vee) \to (f^*M)^\vee$ is compatible with the canonical morphisms to
the double duals.

## Main results

* `DCAG.Chow.pullback_map_toDoubleDual`

## References

* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.PullbackUnitGenerators DCAG.SheafOfModules.TensorPresentations
open scoped TensorProduct

namespace DCAG.Chow

open RingedSpaceModuleAdjunction

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules)

/-- The morphism given by the double dual, on a pure tensor. -/
private theorem map_toDoubleDual_tensorSheafPure (V : X.Opens)
    (a : ((Scheme.Modules.pullback g).obj M).val.obj (op V))
    (b : ((Scheme.Modules.pullback g).obj (dualSheaf M)).val.obj (op V)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
        (((Scheme.Modules.pullback g).map (toDoubleDual M), 𝟙 _) : (_, _) ⟶ (_, _))).val.app (op V)
      (tensorSheafPure X _ _ V (a ⊗ₜ[X.presheaf.obj (op V)] b)) =
    tensorSheafPure X _ _ V (((Scheme.Modules.pullback g).map (toDoubleDual M)).val.app (op V) a
      ⊗ₜ[X.presheaf.obj (op V)] b) :=
  tensorSheafMap_tensorSheafPure _ _ _ _ _

/-- The pulled-back evaluation of $M^\vee$ on the double dual is that of $M$ with the factors
interchanged. -/
private theorem map_toDoubleDual_comp_pullbackEvaluation :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
        (((Scheme.Modules.pullback g).map (toDoubleDual M), 𝟙 _) : (_, _) ⟶ (_, _))) ≫
      pullbackEvaluation g (dualSheaf M) =
    (tensorSheafSwap X.toRingedSpace ((Scheme.Modules.pullback g).obj M)
      ((Scheme.Modules.pullback g).obj (dualSheaf M))).hom ≫ pullbackEvaluation g M := by
  refine tensor_hom_ext_of_pullbackUnit g M (dualSheaf M) fun U m s ↦ ?_
  let η := (modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit
  have h₁ := val_app_congr (pullbackEvaluation g (dualSheaf M)) (g ⁻¹ᵁ U)
    ((map_toDoubleDual_tensorSheafPure g M (g ⁻¹ᵁ U) _
      ((η.app (dualSheaf M)).val.app (op U) s)).trans
        (tensorSheafPure_congr _ _ _ (pullback_map_unit_app g (toDoubleDual M) U m) rfl))
  have h₂ := val_app_congr (pullbackEvaluation g M) (g ⁻¹ᵁ U)
    (tensorSheafSwap_app_toTensorSheafSection X.toRingedSpace
      ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj (dualSheaf M)) (g ⁻¹ᵁ U)
        ((η.app M).val.app (op U) m) ((η.app (dualSheaf M)).val.app (op U) s))
  have h₃ := pullbackEvaluation_unit_tmul g (dualSheaf M) U ((toDoubleDual M).val.app (op U) m) s
  have h₄ := pullbackEvaluation_unit_tmul g M U s m
  have h₅ := congrArg (g.app U).hom (toDoubleDual_val_app_apply M U m s)
  exact (comp_val_app _ _ _ _).trans (h₁.trans (h₃.trans (h₅.trans
    (h₄.symm.trans (h₂.symm.trans (comp_val_app _ _ _ _).symm)))))

/-- **The comparison $f^*(M^\vee) \to (f^*M)^\vee$ and the double dual.** -/
theorem pullback_map_toDoubleDual :
    (Scheme.Modules.pullback g).map (toDoubleDual M) ≫ pullbackDualMap g (dualSheaf M) =
      toDoubleDual ((Scheme.Modules.pullback g).obj M) ≫ dualMap (pullbackDualMap g M) := by
  refine hom_ext_dualSheaf_of_terminal fun V a b ↦ ?_
  have h := congrArg (fun t ↦ t.val.app (op V)
    (tensorSheafPure X _ _ V (a ⊗ₜ[X.presheaf.obj (op V)] b)))
      (map_toDoubleDual_comp_pullbackEvaluation g M)
  have h₁ := val_app_congr (pullbackEvaluation g (dualSheaf M)) V
    (map_toDoubleDual_tensorSheafPure g M V a b)
  have h₂ := val_app_congr (pullbackEvaluation g M) V
    (tensorSheafSwap_app_toTensorSheafSection X.toRingedSpace
      ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj (dualSheaf M)) V a b)
  have h₃ := pullbackDualMap_eval g (dualSheaf M) V
    (((Scheme.Modules.pullback g).map (toDoubleDual M)).val.app (op V) a) b
  have h₄ := pullbackDualMap_eval g M V b a
  have h₅ := toDoubleDual_val_app_apply ((Scheme.Modules.pullback g).obj M) V a
    ((pullbackDualMap g M).val.app (op V) b)
  have h₆ := (comp_val_app _ _ _ _).symm.trans (h.trans (comp_val_app _ _ _ _))
  exact h₃.trans (h₁.symm.trans (h₆.trans (h₂.trans (h₄.symm.trans h₅.symm))))

end DCAG.Chow
