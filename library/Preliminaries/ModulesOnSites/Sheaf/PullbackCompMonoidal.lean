/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackCompMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# The pullback of modules along a composition is monoidal

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open DCAG.RingedSpace DCAG.PullbackTensorCoherence
open RingedSpaceModuleAdjunction

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.PullbackCompMonoidal

variable {X X' X'' : RingedSpace.{u, u}} (f : X' ⟶ X) (f' : X'' ⟶ X')

/-- The morphism `(f' ≫ f)^* M ⟶ f'^* f^* M`. -/
def comparison (M : SheafOfModules.{u} (structureRingSheaf X)) :
    (pullbackFunctor (f' ≫ f)).obj M ⟶
      (pullbackFunctor f').obj ((pullbackFunctor f).obj M) :=
  DCAG.Sheaves.RingedSpaceDifferentials.modulePullbackComparison f f' M

/-- `comparison` is an isomorphism. -/
instance isIso_comparison (M : SheafOfModules.{u} (structureRingSheaf X)) :
    IsIso (comparison f f' M) :=
  DCAG.PullbackPseudofunctor.isIso_modulePullbackComparison f f' M

/-- `comparison` is natural. -/
theorem comparison_naturality {M N : SheafOfModules.{u} (structureRingSheaf X)} (φ : M ⟶ N) :
    comparison f f' M ≫ (pullbackFunctor f').map ((pullbackFunctor f).map φ) =
      (pullbackFunctor (f' ≫ f)).map φ ≫ comparison f f' N :=
  DCAG.PullbackPseudofunctor.modulePullbackComparison_naturality f f' φ

/-- `comparison` takes the pullback of a section to the iterated pullback. -/
theorem comparison_pullbackUnit (M : SheafOfModules.{u} (structureRingSheaf X))
    (U : (Opens X.carrier)ᵒᵖ) (m : M.val.obj U) :
    (ConcreteCategory.hom ((comparison f f' M).val.app ((opensMap (f' ≫ f)).op.obj U)))
        (pullbackUnit (f' ≫ f) M U m) =
      pullbackUnit f' ((pullbackFunctor f).obj M) ((opensMap f).op.obj U)
        (pullbackUnit f M U m) := by
  have h := DCAG.PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_hom_app f f' M
  rw [DCAG.PullbackPseudofunctor.modulePullbackCompIso_hom_app f f' M] at h
  exact congrArg (fun φ ↦ (ConcreteCategory.hom (φ.val.app U)) m) h

/-- The pullback of sections along `f'` is natural. -/
private theorem map_pullbackUnit_comp_index {M N : SheafOfModules.{u} (structureRingSheaf X')}
    (g : M ⟶ N) (U : (Opens X.carrier)ᵒᵖ) (x : M.val.obj ((opensMap f).op.obj U)) :
    (ConcreteCategory.hom (((pullbackFunctor f').map g).val.app ((opensMap (f' ≫ f)).op.obj U)))
        (pullbackUnit f' M ((opensMap f).op.obj U) x) =
      pullbackUnit f' N ((opensMap f).op.obj U) (ConcreteCategory.hom (g.val.app _) x) :=
  pullbackUnit_naturality f' g _ x

/-- `comparison` respects the isomorphisms `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`. -/
theorem comparison_tensor (A B : SheafOfModules.{u} (structureRingSheaf X)) :
    comparison f f' (A ⊗ B) ≫ (pullbackFunctor f').map (pullbackTensorComparison f A B) ≫
        pullbackTensorComparison f' ((pullbackFunctor f).obj A)
          ((pullbackFunctor f).obj B) =
      pullbackTensorComparison (f' ≫ f) A B ≫
        (comparison f f' A ⊗ₘ comparison f f' B) := by
  refine pullback_tensor_hom_ext (f' ≫ f) (fun U a b ↦ ?_)
  rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
    SheafOfModules.comp_val_app_apply, pullbackTensorComparison_pullbackUnit,
    tensorHom_tmul, comparison_pullbackUnit, comparison_pullbackUnit,
    comparison_pullbackUnit, map_pullbackUnit_comp_index, pullbackTensorComparison_pullbackUnit]
  exact pullbackTensorComparison_pullbackUnit f' ((pullbackFunctor f).obj A)
    ((pullbackFunctor f).obj B) ((opensMap f).op.obj U) (pullbackUnit f A U a)
    (pullbackUnit f B U b)

/-- `comparison` respects the isomorphisms `f^* O ≅ O`. -/
theorem comparison_unit :
    comparison f f' (𝟙_ (SheafOfModules.{u} (structureRingSheaf X))) ≫
        (pullbackFunctor f').map (pullbackUnitComparison f) ≫ pullbackUnitComparison f' =
      pullbackUnitComparison (f' ≫ f) := by
  refine pullback_hom_ext (f' ≫ f) (fun U r ↦ ?_)
  rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
    comparison_pullbackUnit, map_pullbackUnit_comp_index, pullbackUnitComparison_pullbackUnit f U r,
    pullbackUnitComparison_pullbackUnit (f' ≫ f) U r]
  exact pullbackUnitComparison_pullbackUnit f' ((opensMap f).op.obj U) (sharp f U r)

end DCAG.PullbackCompMonoidal
