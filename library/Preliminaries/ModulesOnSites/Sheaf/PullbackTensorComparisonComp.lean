/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Composition
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorAlongAComposite
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided

/-!
# The pullback of modules along a composition respects tensor products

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

section Comp

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The isomorphism `f^* g^* ≅ (f ≫ g)^*`. -/
noncomputable abbrev pullbackCompIso :
    pullbackFunctor g ⋙ pullbackFunctor f ≅ pullbackFunctor (f ≫ g) :=
  DCAG.DerivedPullback.Composition.modulePullbackComp f g

variable {A B A' B' : SheafOfModules.{u} (structureRingSheaf Z)}

/-- The tensor product of two morphisms of sheaves of modules is `u ⊗ₘ v`. -/
theorem tensorSheaf_map_eq_tensorHom (u : A ⟶ A') (v : B ⟶ B') :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Z)).presheaf, ((Z)).IsSheaf⟩))).map ((u, v) : ((A, B) : _ × _) ⟶ (A', B')) = u ⊗ₘ v :=
  tensor_hom_ext (A := A) (B := B) fun U a b ↦
    (DCAG.TensorSheafWorld.tensorSheafBifunctor_map_val_app_tensorSheafUnit
        _ _ _ u v U a b).trans
      (tensorHom_tmul u v U a b).symm

/-- `(f ≫ g)^* ≅ f^* g^*` takes the pullback of a section to the iterated pullback. -/
theorem pullbackCompIso_app_inv_pullbackUnit (M : SheafOfModules.{u} (structureRingSheaf Z))
    (U : (Opens Z.carrier)ᵒᵖ) (x : M.val.obj U) :
    ((pullbackCompIso f g).app M).inv.val.app
        ((opensMap f).op.obj ((opensMap g).op.obj U)) (pullbackUnit (f ≫ g) M U x) =
      pullbackUnit f ((pullbackFunctor g).obj M) ((opensMap g).op.obj U)
        (pullbackUnit g M U x) := by
  rw [← DCAG.PullbackTensorComposition.modulePullbackComp_hom_app_pullbackUnit f g M U x]
  exact SheafOfModules.iso_inv_hom_app_apply ((pullbackCompIso f g).app M) _ _

end Comp

section Monoidal

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- `pullbackCompIso` respects the isomorphisms `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`. -/
theorem pullbackTensorComparison_comp (A B : SheafOfModules.{u} (structureRingSheaf Z)) :
    (pullbackCompIso f g).hom.app (A ⊗ B) ≫ pullbackTensorComparison (f ≫ g) A B =
      (pullbackFunctor f).map (pullbackTensorComparison g A B) ≫
        pullbackTensorComparison f ((pullbackFunctor g).obj A) ((pullbackFunctor g).obj B) ≫
          ((pullbackCompIso f g).hom.app A ⊗ₘ (pullbackCompIso f g).hom.app B) := by
  rw [← tensorSheaf_map_eq_tensorHom]
  exact DCAG.PullbackTensorComposition.comparison_comp f g A B

/-- `pullbackCompIso` respects the isomorphisms `f^* O ≅ O`. -/
theorem pullbackUnitComparison_comp :
    (pullbackCompIso f g).hom.app (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) ≫
        pullbackUnitComparison (f ≫ g) =
      (pullbackFunctor f).map (pullbackUnitComparison g) ≫ pullbackUnitComparison f := by
  refine ((pullbackCompIso f g).app
    (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z)))).eq_inv_comp.mp
      (pullback_hom_ext (f ≫ g) fun U r ↦ ?_)
  change (pullbackUnitComparison (f ≫ g)).val.app ((opensMap (f ≫ g)).op.obj U)
        (pullbackUnit (f ≫ g) (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) U r) =
      (pullbackUnitComparison f).val.app ((opensMap f).op.obj ((opensMap g).op.obj U))
        (((pullbackFunctor f).map (pullbackUnitComparison g)).val.app
          ((opensMap f).op.obj ((opensMap g).op.obj U))
          (((pullbackCompIso f g).app
                (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z)))).inv.val.app
            ((opensMap f).op.obj ((opensMap g).op.obj U))
            (pullbackUnit (f ≫ g) (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) U r)))
  rw [pullbackCompIso_app_inv_pullbackUnit, pullbackUnit_naturality,
    pullbackUnitComparison_pullbackUnit g U r,
    pullbackUnitComparison_pullbackUnit f ((opensMap g).op.obj U) (sharp g U r)]
  exact (pullbackUnitComparison_pullbackUnit (f ≫ g) U r)

end Monoidal

end DCAG.PullbackTensorCoherence
