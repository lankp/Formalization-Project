/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackAlgebraIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison

/-!
# The inverse image of the structure sheaf

## Main definitions

* `DCAG.PullbackAlgebra.unitComparison`: the morphism `f^* 𝒪_Y ⟶ 𝒪_X`.
* `DCAG.PullbackAlgebra.pullbackUnitIso`: the isomorphism `f^* 𝒪_Y ≅ 𝒪_X`.

## Main results

* `DCAG.PullbackAlgebra.final_opensMap`: the functor `f⁻¹` on open sets is final.
* `DCAG.PullbackAlgebra.isIso_unitComparison`: the morphism `f^* 𝒪_Y ⟶ 𝒪_X` is an isomorphism.
* `DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit`: the isomorphism `f^* 𝒪_Y ≅ 𝒪_X` sends the
  inverse image of a function to its image under `f^♯`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace

open scoped TensorProduct

universe u

namespace DCAG.PullbackAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### Finality of the inverse-image functor on open subsets -/

/-- The functor `f⁻¹` on open sets is final. -/
instance final_opensMap : (opensMap f).Final where
  out V := by
    let top : StructuredArrow V (opensMap f) :=
      StructuredArrow.mk (Y := (⊤ : Opens Y.carrier)) (homOfLE (by simp))
    have hto : ∀ j : StructuredArrow V (opensMap f), j ⟶ top := fun j ↦
      StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
    have : Nonempty (StructuredArrow V (opensMap f)) := ⟨top⟩
    exact zigzag_isConnected fun j₁ j₂ ↦
      (Relation.ReflTransGen.single (Zag.of_hom (hto j₁))).tail (Zag.of_inv (hto j₂))

/-- The category of modules on a ringed space has countable direct sums. -/
instance hasColimitsOfShape_discrete_nat (Z : RingedSpace.{u, u}) :
    HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{u} (structureRingSheaf Z)) :=
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    (structureRingSheaf Z) (Discrete ℕ)

/-! ### Pullback of the structure sheaf -/

/-- The morphism `f^* 𝒪_Y ⟶ 𝒪_X`. -/
noncomputable def unitComparison :
    (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) ⟶
      SheafOfModules.unit (structureRingSheaf X) :=
  SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)

/-- The morphism `f^* 𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_unitComparison : IsIso (unitComparison f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (structureSheafHom f)

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X`. -/
noncomputable def pullbackUnitIso :
    (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) ≅
      SheafOfModules.unit (structureRingSheaf X) :=
  asIso (unitComparison f)

/-- The morphism of `pullbackUnitIso` is `unitComparison`. -/
@[simp]
theorem pullbackUnitIso_hom : (pullbackUnitIso f).hom = unitComparison f := rfl

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X` sends the inverse image of a function to its image under `f^♯`.
-/
theorem pullbackUnitIso_hom_pullbackUnit (U : (Opens Y.carrier)ᵒᵖ)
    (a : (structureRingSheaf Y).obj.obj U) :
    (pullbackUnitIso f).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f (SheafOfModules.unit (structureRingSheaf Y)) U a) =
      sharp f U a :=
  (SheafOfModules.GradedAlgebra.homEquiv_symm_val_app_unit f
      (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) U a).trans
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply (structureSheafHom f) a)

end DCAG.PullbackAlgebra

end
