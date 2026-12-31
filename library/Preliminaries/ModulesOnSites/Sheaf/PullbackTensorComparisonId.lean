/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonId.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# The pullback of modules along the identity is monoidal

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace PresheafOfModules

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.PullbackTensorCoherence

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable (Z : RingedSpace.{u, u})

/-- The pullback along the identity is the identity. -/
noncomputable abbrev pullbackIdIso :
    pullbackFunctor (𝟙 Z) ≅ 𝟭 (SheafOfModules.{u} (structureRingSheaf Z)) :=
  DCAG.PullbackPseudofunctor.modulePullbackIdIso Z

/-- `pullbackIdIso` takes the pullback of a section to the section. -/
theorem pullbackIdIso_hom_app_pullbackUnit
    (M : SheafOfModules.{u} (structureRingSheaf Z)) (U : (Opens Z.carrier)ᵒᵖ)
    (x : M.val.obj U) :
    ((pullbackIdIso Z).hom.app M).val.app ((opensMap (𝟙 Z)).op.obj U)
        (pullbackUnit (𝟙 Z) M U x) = x := by
  have h := DCAG.PullbackPseudofunctor.unit_comp_map_modulePullbackIdIso_hom_app Z M
  exact congrArg
    (fun k : M ⟶ (modulePushforward (𝟙 Z)).obj M ↦ k.val.app U x) h

/-- The structure morphism of the identity is the identity. -/
theorem sharp_id (U : (Opens Z.carrier)ᵒᵖ) (r : (structureRingSheaf Z).obj.obj U) :
    sharp (𝟙 Z) U r = r :=
  rfl

/-- `pullbackIdIso` respects the isomorphism `f^* O ≅ O`. -/
theorem pullbackUnitComparison_id :
    (pullbackIdIso Z).hom.app (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) =
      pullbackUnitComparison (𝟙 Z) :=
  pullback_hom_ext (𝟙 Z) fun U r ↦
    (pullbackIdIso_hom_app_pullbackUnit Z
        (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) U r).trans
      ((sharp_id Z U r).symm.trans
        (pullbackUnitComparison_pullbackUnit (𝟙 Z) U r).symm)

variable {Z}

/-- `pullbackIdIso` respects the isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`. -/
theorem pullbackTensorComparison_id (A B : SheafOfModules.{u} (structureRingSheaf Z)) :
    (pullbackIdIso Z).hom.app (A ⊗ B) =
      pullbackTensorComparison (𝟙 Z) A B ≫
        ((pullbackIdIso Z).hom.app A ⊗ₘ (pullbackIdIso Z).hom.app B) :=
  pullback_tensor_hom_ext (𝟙 Z) fun U a b ↦ by
    rw [pullbackIdIso_hom_app_pullbackUnit, SheafOfModules.comp_val_app_apply,
      pullbackTensorComparison_pullbackUnit, tensorHom_tmul,
      pullbackIdIso_hom_app_pullbackUnit, pullbackIdIso_hom_app_pullbackUnit]
    exact rfl

end DCAG.PullbackTensorCoherence
