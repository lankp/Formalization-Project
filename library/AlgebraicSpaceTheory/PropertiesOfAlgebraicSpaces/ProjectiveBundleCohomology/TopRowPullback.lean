/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/TopRowPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjectiveBundleCohomology.PullbackWedge
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Composite
public import Preliminaries.CohomologyOfSheaves.RelativeLeray.Basic
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.SingleDegreeUnit
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.IsoDerived
public import SchemeTheory.MorphismsOfSchemes.Differentials.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration

/-!
# The contraction with the dual of a module under pullback

For a finite locally free module `A` on a scheme, `L ⊗ A^∨ ≅ SheafHom(A, L)` is adjoint to the
contraction `(L ⊗ A^∨) ⊗ A ⟶ L`, `(l ⊗ λ) ⊗ a ↦ λ(a) l`. The contraction commutes with pullback
along a morphism of schemes, through the dual base-change map `f^*(A^∨) ≅ (f^* A)^∨`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.RingedSpace RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf dualMap)
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

section DualNaturality

open DCAG.Chow in
/-- The pulled-back evaluation pairing is natural in the module. -/
public theorem pullbackEvaluation_naturality {W Y : Scheme.{u}} (t : W ⟶ Y) {M₁ M₂ : Y.Modules}
    (c : M₁ ⟶ M₂) :
    tensorMap (Z := W.toRingedSpace)
        ((Scheme.Modules.pullback t).map (dualMap c)) (𝟙 _) ≫ pullbackEvaluation t M₁ =
      tensorMap (Z := W.toRingedSpace) (𝟙 _)
        ((Scheme.Modules.pullback t).map c) ≫ pullbackEvaluation t M₂ := by
  refine tensor_hom_ext_of_pullbackUnit t (dualSheaf M₂) M₁ (fun U s m => ?_)
  refine (comp_val_app _ _ _ _).trans ?_
  refine Eq.trans ?_ (comp_val_app _ _ _ _).symm
  refine (val_app_congr _ _ ((tensorSheafMap_tensorSheafPure _ _ _ _ _).trans
    (tensorSheafPure_congr _ _ _ (pullback_map_unit_app t (dualMap c) U s) rfl))).trans ?_
  refine Eq.trans ?_ (val_app_congr _ _ ((tensorSheafMap_tensorSheafPure _ _ _ _ _).trans
    (tensorSheafPure_congr _ _ _ rfl (pullback_map_unit_app t c U m)))).symm
  exact (pullbackEvaluation_unit_tmul t M₁ U _ m).trans
    (pullbackEvaluation_unit_tmul t M₂ U s _).symm

open DCAG.Chow in
/-- **The dual base-change map is natural in the module**: for `c : M₁ ⟶ M₂`,
`t^*(c^∨) : t^*(M₂^∨) ⟶ t^*(M₁^∨)` corresponds to `(t^* c)^∨`. -/
public theorem pullbackDualMap_naturality {W Y : Scheme.{u}} (t : W ⟶ Y) {M₁ M₂ : Y.Modules}
    (c : M₁ ⟶ M₂) :
    (Scheme.Modules.pullback t).map (dualMap c) ≫ pullbackDualMap t M₁ =
      pullbackDualMap t M₂ ≫ dualMap ((Scheme.Modules.pullback t).map c) := by
  refine hom_ext_dualSheaf_of_terminal (fun V a b => ?_)
  have e1 : (tensorMap (Z := W.toRingedSpace)
        ((Scheme.Modules.pullback t).map (dualMap c)) (𝟙 _) ≫ pullbackEvaluation t M₁).val.app
          (op V) (tensorSheafPure W _ _ V (a ⊗ₜ[W.presheaf.obj (op V)] b)) =
      (pullbackEvaluation t M₁).val.app (op V) (tensorSheafPure W _ _ V
        (((Scheme.Modules.pullback t).map (dualMap c)).val.app (op V) a ⊗ₜ[W.presheaf.obj (op V)]
          b)) :=
    (comp_val_app _ _ _ _).trans (val_app_congr _ _ (tensorSheafMap_tensorSheafPure _ _ _ _ _))
  have e2 : (tensorMap (Z := W.toRingedSpace) (𝟙 _)
        ((Scheme.Modules.pullback t).map c) ≫ pullbackEvaluation t M₂).val.app
          (op V) (tensorSheafPure W _ _ V (a ⊗ₜ[W.presheaf.obj (op V)] b)) =
      (pullbackEvaluation t M₂).val.app (op V) (tensorSheafPure W _ _ V
        (a ⊗ₜ[W.presheaf.obj (op V)] ((Scheme.Modules.pullback t).map c).val.app (op V) b)) :=
    (comp_val_app _ _ _ _).trans (val_app_congr _ _ (tensorSheafMap_tensorSheafPure _ _ _ _ _))
  refine (pullbackDualMap_eval t M₁ V _ _).trans ?_
  exact e1.symm.trans ((congrArg (fun φ => φ.val.app (op V)
    (tensorSheafPure W _ _ V (a ⊗ₜ[W.presheaf.obj (op V)] b)))
    (pullbackEvaluation_naturality t c)).trans (e2.trans (pullbackDualMap_eval t M₂ V a _).symm))

end DualNaturality

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
