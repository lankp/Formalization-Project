/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/DualBaseChangeCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; the proofs divided; reduced to the declarations that this library
needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSwap
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualPullback
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The dual of a pullback along a composition

The comparison $f^*(N^\vee) \to (f^*N)^\vee$ is compatible with compositions of morphisms.

## Main results

* `DCAG.Chow.pullbackDualMap_comp`

## References

* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
-/

public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open CategoryTheory.MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.PullbackUnitGenerators

namespace DCAG.Chow

open RingedSpaceModuleAdjunction

variable {W Y X : Scheme.{u}}

/-- The comparison on a section that comes from $X$. -/
private theorem pullbackComp_inv_map_pullbackDualMap_unit (t : W ⟶ Y) (g : Y ⟶ X) (N : X.Modules)
    (U : X.Opens) (s : (dualSheaf N).val.obj (op U)) :
    ((Scheme.Modules.pullbackComp t g).inv.app (dualSheaf N) ≫
      (Scheme.Modules.pullback t).map (pullbackDualMap g N)).val.app
      (op ((t ≫ g) ⁻¹ᵁ U))
      (((modulePullbackPushforwardAdjunction (t ≫ g).toLRSHom.toShHom).unit.app
        (dualSheaf N)).val.app (op U) s) =
    ((modulePullbackPushforwardAdjunction t.toLRSHom.toShHom).unit.app
        (dualSheaf ((modulePullback g.toLRSHom.toShHom).obj N))).val.app (op (g ⁻¹ᵁ U))
      ((pullbackDualMap g N).val.app (op (g ⁻¹ᵁ U))
        (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
          (dualSheaf N)).val.app (op U) s)) :=
  (comp_val_app _ _ _ _).trans
    ((congrArg (fun z => ((Scheme.Modules.pullback t).map
          (pullbackDualMap g N)).val.app (op ((t ≫ g) ⁻¹ᵁ U)) z)
        (Scheme.Modules.pullbackComp_inv_unit t g (dualSheaf N) U s)).trans
      (pullback_map_unit_app t (pullbackDualMap g N) (g ⁻¹ᵁ U) _))

/-- The comparison on the pure tensor of two sections that come from $X$. -/
private theorem sheafTensor_map_pullbackComp_pure (t : W ⟶ Y) (g : Y ⟶ X) (N : X.Modules)
    (U : X.Opens) (s : (dualSheaf N).val.obj (op U)) (m : N.val.obj (op U)) :
    (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
      ((((Scheme.Modules.pullbackComp t g).inv.app (dualSheaf N) ≫
          (Scheme.Modules.pullback t).map (pullbackDualMap g N)),
        ((Scheme.Modules.pullbackComp t g).inv.app N)) : (_, _) ⟶ (_, _)))).val.app
      (op ((t ≫ g) ⁻¹ᵁ U))
      (tensorSheafPure W ((modulePullback (t ≫ g).toLRSHom.toShHom).obj (dualSheaf N))
        ((modulePullback (t ≫ g).toLRSHom.toShHom).obj N) ((t ≫ g) ⁻¹ᵁ U)
        (((modulePullbackPushforwardAdjunction (t ≫ g).toLRSHom.toShHom).unit.app
            (dualSheaf N)).val.app (op U) s ⊗ₜ[W.presheaf.obj (op ((t ≫ g) ⁻¹ᵁ U))]
          ((modulePullbackPushforwardAdjunction (t ≫ g).toLRSHom.toShHom).unit.app
            N).val.app (op U) m)) =
    tensorSheafPure W
        ((modulePullback t.toLRSHom.toShHom).obj
          (dualSheaf ((modulePullback g.toLRSHom.toShHom).obj N)))
        ((modulePullback t.toLRSHom.toShHom).obj
          ((modulePullback g.toLRSHom.toShHom).obj N)) ((t ≫ g) ⁻¹ᵁ U)
      (((modulePullbackPushforwardAdjunction t.toLRSHom.toShHom).unit.app
            (dualSheaf ((modulePullback g.toLRSHom.toShHom).obj N))).val.app
          (op (g ⁻¹ᵁ U))
          ((pullbackDualMap g N).val.app (op (g ⁻¹ᵁ U))
            (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
              (dualSheaf N)).val.app (op U) s)) ⊗ₜ[W.presheaf.obj (op ((t ≫ g) ⁻¹ᵁ U))]
        ((modulePullbackPushforwardAdjunction t.toLRSHom.toShHom).unit.app
            ((modulePullback g.toLRSHom.toShHom).obj N)).val.app (op (g ⁻¹ᵁ U))
          (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app N).val.app
            (op U) m)) :=
  (tensorSheafMap_tensorSheafPure _ _ _ _ _).trans (tensorSheafPure_congr _ _ _
    (pullbackComp_inv_map_pullbackDualMap_unit t g N U s)
    (Scheme.Modules.pullbackComp_inv_unit t g N U m))

/-- **The pulled-back evaluation pairing of a composite.**  The pairing
`(t ≫ g)^*(N^∨) ⊗ (t ≫ g)^*N ⟶ 𝒪_W` obtained by pulling back the evaluation pairing of `N`
along `t ≫ g` is the pairing `t^*((g^*N)^∨) ⊗ t^*(g^*N) ⟶ 𝒪_W` of the second factor, precomposed
with the comparison `AlgebraicGeometry.Scheme.Modules.pullbackComp` of `(t ≫ g)^*` with `t^* g^*`
([Stacks Project, Tag 0097]) and with the dual
base-change map of `g` pulled back along `t`. -/
theorem pullbackEvaluation_comp (t : W ⟶ Y) (g : Y ⟶ X) (N : X.Modules) :
    pullbackEvaluation (t ≫ g) N =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
        ((((Scheme.Modules.pullbackComp t g).inv.app (dualSheaf N) ≫
            (Scheme.Modules.pullback t).map (pullbackDualMap g N)),
          ((Scheme.Modules.pullbackComp t g).inv.app N)) : (_, _) ⟶ (_, _))) ≫
        pullbackEvaluation t ((Scheme.Modules.pullback g).obj N) := by
  refine tensor_hom_ext_of_pullbackUnit (t ≫ g) (dualSheaf N) N (fun U s m => ?_)
  refine (pullbackEvaluation_unit_tmul (t ≫ g) N U s m).trans ?_
  refine Eq.symm ((comp_val_app _ _ _ _).trans ?_)
  refine (val_app_congr _ _ (sheafTensor_map_pullbackComp_pure t g N U s m)).trans ?_
  refine (pullbackEvaluation_unit_tmul t ((modulePullback g.toLRSHom.toShHom).obj N)
    (g ⁻¹ᵁ U) _ _).trans ?_
  exact congrArg (fun z => (t.app (g ⁻¹ᵁ U)).hom z)
    ((pullbackDualMap_eval g N (g ⁻¹ᵁ U) _ _).trans
      (pullbackEvaluation_unit_tmul g N U s m))

/-- The comparison on a section of the iterated pullback. -/
private theorem pullbackComp_inv_map_pullbackDualMap_hom (t : W ⟶ Y) (g : Y ⟶ X) (N : X.Modules)
    (V : W.Opens)
    (a : ((Scheme.Modules.pullback t).obj
      ((Scheme.Modules.pullback g).obj (dualSheaf N))).val.obj (op V)) :
    ((Scheme.Modules.pullbackComp t g).inv.app (dualSheaf N) ≫
      (Scheme.Modules.pullback t).map (pullbackDualMap g N)).val.app (op V)
      (((Scheme.Modules.pullbackComp t g).hom.app (dualSheaf N)).val.app (op V) a) =
    ((Scheme.Modules.pullback t).map (pullbackDualMap g N)).val.app (op V) a :=
  (comp_val_app _ _ _ _).trans
    (congrArg (fun z => ((Scheme.Modules.pullback t).map
        (pullbackDualMap g N)).val.app (op V) z)
      (iso_inv_val_app_hom_val_app ((Scheme.Modules.pullbackComp t g).app (dualSheaf N))
        V a))

/-- The comparison on a pure tensor of sections of the iterated pullbacks. -/
private theorem sheafTensor_map_pullbackComp_hom_pure (t : W ⟶ Y) (g : Y ⟶ X) (N : X.Modules)
    (V : W.Opens)
    (a : ((Scheme.Modules.pullback t).obj
      ((Scheme.Modules.pullback g).obj (dualSheaf N))).val.obj (op V))
    (b : ((Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback g).obj N)).val.obj (op V)) :
    (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
      ((((Scheme.Modules.pullbackComp t g).inv.app (dualSheaf N) ≫
          (Scheme.Modules.pullback t).map (pullbackDualMap g N)),
        ((Scheme.Modules.pullbackComp t g).inv.app N)) : (_, _) ⟶ (_, _)))).val.app
      (op V)
      (tensorSheafPure W ((modulePullback (t ≫ g).toLRSHom.toShHom).obj (dualSheaf N))
        ((modulePullback (t ≫ g).toLRSHom.toShHom).obj N) V
        (((Scheme.Modules.pullbackComp t g).hom.app (dualSheaf N)).val.app (op V) a
          ⊗ₜ[W.presheaf.obj (op V)]
          ((Scheme.Modules.pullbackComp t g).hom.app N).val.app (op V) b)) =
    tensorSheafPure W
        ((modulePullback t.toLRSHom.toShHom).obj
          (dualSheaf ((modulePullback g.toLRSHom.toShHom).obj N)))
        ((modulePullback t.toLRSHom.toShHom).obj
          ((modulePullback g.toLRSHom.toShHom).obj N)) V
      (((Scheme.Modules.pullback t).map (pullbackDualMap g N)).val.app (op V) a
        ⊗ₜ[W.presheaf.obj (op V)] b) :=
  (tensorSheafMap_tensorSheafPure _ _ _ _ _).trans (tensorSheafPure_congr _ _ _
    (pullbackComp_inv_map_pullbackDualMap_hom t g N V a)
    (iso_inv_val_app_hom_val_app ((Scheme.Modules.pullbackComp t g).app N) V b))

/-- **The dual base-change map is compatible with composition of morphisms of schemes.** For `t : W
⟶ Y`, `g : Y ⟶ X` and a module `N` on `X`, the dual base-change map `pullbackDualMap (t ≫ g) N : (t
≫ g)^*(N^∨) ⟶ ((t ≫ g)^* N)^∨` ([Stacks Project, Tag 0GMX]) agrees with the dual base-change map of
`g` pulled back along `t`, followed by the dual base-change map of `t`. The comparison
`AlgebraicGeometry.Scheme.Modules.pullbackComp` of `(t ≫ g)^*` with `t^* g^*` identifies the sources
and the modules that are dualised. -/
theorem pullbackDualMap_comp (t : W ⟶ Y) (g : Y ⟶ X) (N : X.Modules) :
    (Scheme.Modules.pullbackComp t g).hom.app (dualSheaf N) ≫
        pullbackDualMap (t ≫ g) N ≫
          dualMap ((Scheme.Modules.pullbackComp t g).hom.app N) =
      (Scheme.Modules.pullback t).map (pullbackDualMap g N) ≫
        pullbackDualMap t ((Scheme.Modules.pullback g).obj N) := by
  refine hom_ext_dualSheaf_of_terminal (fun V a b => ?_)
  have hL : (((pullbackDualMap (t ≫ g) N).val.app (op V)
            (((Scheme.Modules.pullbackComp t g).hom.app (dualSheaf N)).val.app (op V) a)).app
          (op (Over.mk (𝟙 V)))).hom
        (((Scheme.Modules.pullbackComp t g).hom.app N).val.app (op V) b) =
      (pullbackEvaluation t ((modulePullback g.toLRSHom.toShHom).obj N)).val.app (op V)
        (tensorSheafPure W
          ((modulePullback t.toLRSHom.toShHom).obj
            (dualSheaf ((modulePullback g.toLRSHom.toShHom).obj N)))
          ((modulePullback t.toLRSHom.toShHom).obj
            ((modulePullback g.toLRSHom.toShHom).obj N)) V
          (((Scheme.Modules.pullback t).map (pullbackDualMap g N)).val.app (op V) a
            ⊗ₜ[W.presheaf.obj (op V)] b)) := by
    refine (pullbackDualMap_eval (t ≫ g) N V _ _).trans ?_
    rw [pullbackEvaluation_comp t g N]
    exact (comp_val_app _ _ _ _).trans (val_app_congr _ _
      (sheafTensor_map_pullbackComp_hom_pure t g N V a b))
  exact hL.trans (pullbackDualMap_eval t ((modulePullback g.toLRSHom.toShHom).obj N) V _ b).symm

end DCAG.Chow
