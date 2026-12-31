/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackSheafTensorMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree

/-!
# The pullback of modules is monoidal for the tensor product of sheaves

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open DCAG.RingedSpace

universe u

namespace DCAG.PullbackSheafTensor

/-- The monoidal structure on sheaves of modules on a ringed space. -/
@[instance_reducible] local instance monoidalSheafTensor (Z : RingedSpace.{u, u}) :
    MonoidalCategory (_root_.SheafOfModules.{u} (structureRingSheaf Z)) :=
  _root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B`. -/
def sheafTensorComparison (A B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj (A ⊗ B) ⟶
      (pullbackFunctor f).obj A ⊗ (pullbackFunctor f).obj B :=
  comparison f A B

/-- `sheafTensorComparison` is an isomorphism. -/
instance isIso_sheafTensorComparison
    (A B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    IsIso (sheafTensorComparison f A B) :=
  DCAG.PullbackTensor.isIso_comparison f A B

/-- The isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`. -/
def sheafTensorComparisonIso (A B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj (A ⊗ B) ≅
      (pullbackFunctor f).obj A ⊗ (pullbackFunctor f).obj B :=
  asIso (sheafTensorComparison f A B)

/-- `sheafTensorComparisonIso` is `sheafTensorComparison`. -/
theorem sheafTensorComparisonIso_hom
    (A B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (sheafTensorComparisonIso f A B).hom = sheafTensorComparison f A B :=
  rfl

/-- The isomorphism `f^* O_Y ≅ O_X`. -/
def sheafTensorUnitIso :
    (pullbackFunctor f).obj (𝟙_ (_root_.SheafOfModules.{u} (structureRingSheaf Y))) ≅
      𝟙_ (_root_.SheafOfModules.{u} (structureRingSheaf X)) :=
  pullbackObjUnitIso f

/-- `sheafTensorComparison` is natural, for given tensor products of the morphisms. -/
private theorem sheafTensorComparison_naturality_aux
    {A A' B B' : _root_.SheafOfModules.{u} (structureRingSheaf Y)} (v : A ⟶ A') (w : B ⟶ B')
    (m : A ⊗ B ⟶ A' ⊗ B') (m' : (pullbackFunctor f).obj A ⊗ (pullbackFunctor f).obj B ⟶
      (pullbackFunctor f).obj A' ⊗ (pullbackFunctor f).obj B')
    (hm : (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      Y.sheaf)).map (X := (A, B)) (Y := (A', B')) (v, w) = m)
    (hm' : (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.sheaf)).map (X := ((pullbackFunctor f).obj A, (pullbackFunctor f).obj B))
        (Y := ((pullbackFunctor f).obj A', (pullbackFunctor f).obj B'))
        ((pullbackFunctor f).map v, (pullbackFunctor f).map w) = m') :
    sheafTensorComparison f A B ≫ m' =
      (pullbackFunctor f).map m ≫ sheafTensorComparison f A' B' := by
  subst hm hm'
  exact ((comparisonNatTrans f).naturality ((v, w) : (A, B) ⟶ (A', B'))).symm

/-- `sheafTensorComparison` is natural in the first variable. -/
theorem sheafTensorComparison_naturality_left
    {A A' : _root_.SheafOfModules.{u} (structureRingSheaf Y)} (v : A ⟶ A')
    (B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    sheafTensorComparison f A B ≫ ((pullbackFunctor f).map v ▷ (pullbackFunctor f).obj B) =
      (pullbackFunctor f).map (v ▷ B) ≫ sheafTensorComparison f A' B :=
  sheafTensorComparison_naturality_aux f v (𝟙 B) _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Y.sheaf v (𝟙 B)).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_map_app Y.sheaf v B).symm)
    (by
      rw [CategoryTheory.Functor.map_id]
      exact (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf _ _).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf _ _).symm)

/-- `sheafTensorComparison` is natural in the second variable. -/
theorem sheafTensorComparison_naturality_right
    (A : _root_.SheafOfModules.{u} (structureRingSheaf Y))
    {B B' : _root_.SheafOfModules.{u} (structureRingSheaf Y)} (w : B ⟶ B') :
    sheafTensorComparison f A B ≫ ((pullbackFunctor f).obj A ◁ (pullbackFunctor f).map w) =
      (pullbackFunctor f).map (A ◁ w) ≫ sheafTensorComparison f A B' :=
  sheafTensorComparison_naturality_aux f (𝟙 A) w _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Y.sheaf (𝟙 A) w).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map Y.sheaf A w).symm)
    (by
      rw [CategoryTheory.Functor.map_id]
      exact (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf _ _).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map X.sheaf _ _).symm)

/-- The tensor products of `f^* A` with `sheafTensorComparison` in the two monoidal structures
agree. -/
theorem sheafTensorComparison_whiskerLeft_eq_strict
    (A B D : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj A ◁ sheafTensorComparison f B D =
      @MonoidalCategoryStruct.whiskerLeft _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct
        ((pullbackFunctor f).obj A) _ _
        (DCAG.PullbackTensorCoherence.pullbackTensorComparison f B D) :=
  whiskerLeft_eq_strict ((pullbackFunctor f).obj A) (sheafTensorComparison f B D)

/-- The tensor products of `sheafTensorComparison` with `f^* D` in the two monoidal structures
agree. -/
theorem sheafTensorComparison_whiskerRight_eq_strict
    (A B D : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    sheafTensorComparison f A B ▷ (pullbackFunctor f).obj D =
      @MonoidalCategoryStruct.whiskerRight _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct _ _
        (DCAG.PullbackTensorCoherence.pullbackTensorComparison f A B)
        ((pullbackFunctor f).obj D) :=
  whiskerRight_eq_strict (sheafTensorComparison f A B) ((pullbackFunctor f).obj D)

/-- `sheafTensorComparison` respects the associators. -/
theorem sheafTensorComparison_associator
    (A B D : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).map (α_ A B D).hom ≫ sheafTensorComparison f A (B ⊗ D) ≫
        ((pullbackFunctor f).obj A ◁ sheafTensorComparison f B D) =
      sheafTensorComparison f (A ⊗ B) D ≫
        (sheafTensorComparison f A B ▷ (pullbackFunctor f).obj D) ≫
          (α_ ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B)
            ((pullbackFunctor f).obj D)).hom := by
  have sourceAssociator := associator_eq_strict (Z := Y) A B D
  have targetAssociator := associator_eq_strict (Z := X) ((pullbackFunctor f).obj A)
    ((pullbackFunctor f).obj B) ((pullbackFunctor f).obj D)
  refine (congrArg₂ (· ≫ ·) (congrArg (pullbackFunctor f).map sourceAssociator)
    (congrArg₂ (· ≫ ·) rfl (sheafTensorComparison_whiskerLeft_eq_strict f A B D))).trans ?_
  refine (DCAG.PullbackTensorCoherence.pullbackTensorComparison_associator f A B D).trans ?_
  exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·)
    (sheafTensorComparison_whiskerRight_eq_strict f A B D).symm targetAssociator.symm)

/-- Two factors of a composition may be replaced by equal ones. -/
private theorem eq_comp_comp_of_eq {C : Type*} [Category C] {P Q R S : C} {g : P ⟶ S} {c : P ⟶ Q}
    {T w : Q ⟶ R} {t u : R ⟶ S} (h : g = c ≫ T ≫ t) (hT : T = w) (hu : u = t) :
    g = c ≫ w ≫ u := by
  rw [h, hT, hu]

/-- `sheafTensorComparison` respects the left unitors. -/
theorem sheafTensorComparison_leftUnitor
    (M : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).map (λ_ M).hom =
      sheafTensorComparison f (𝟙_ (_root_.SheafOfModules.{u} (structureRingSheaf Y))) M ≫
        ((sheafTensorUnitIso f).hom ▷ (pullbackFunctor f).obj M) ≫
          (λ_ ((pullbackFunctor f).obj M)).hom :=
  eq_comp_comp_of_eq
    ((congrArg (pullbackFunctor f).map (leftUnitor_sheafTensor_eq Y M)).trans
      (comparison_leftUnitor f M).symm)
    ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf
      (sheafTensorUnitIso f).hom (𝟙 ((pullbackFunctor f).obj M))).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf
          (sheafTensorUnitIso f).hom ((pullbackFunctor f).obj M)).symm)
    (leftUnitor_sheafTensor_eq X ((pullbackFunctor f).obj M))

/-- `sheafTensorComparison` respects the right unitors. -/
theorem sheafTensorComparison_rightUnitor
    (M : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).map (ρ_ M).hom =
      sheafTensorComparison f M (𝟙_ (_root_.SheafOfModules.{u} (structureRingSheaf Y))) ≫
        ((pullbackFunctor f).obj M ◁ (sheafTensorUnitIso f).hom) ≫
          (ρ_ ((pullbackFunctor f).obj M)).hom :=
  eq_comp_comp_of_eq
    ((congrArg (pullbackFunctor f).map (rightUnitor_sheafTensor_eq Y M)).trans
      (comparison_rightUnitor f M).symm)
    ((DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf
      (𝟙 ((pullbackFunctor f).obj M)) (sheafTensorUnitIso f).hom).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map X.sheaf
          ((pullbackFunctor f).obj M) (sheafTensorUnitIso f).hom).symm)
    (rightUnitor_sheafTensor_eq X ((pullbackFunctor f).obj M))

/-- The data of a monoidal functor on `f^*`. -/
def coreMonoidal : (pullbackFunctor f).CoreMonoidal :=
  Functor.CoreMonoidal.mk'
    (εIso := (sheafTensorUnitIso f).symm)
    (μIso := fun A B ↦ (sheafTensorComparisonIso f A B).symm)
    (μIso_inv_natural_left := fun v B ↦ sheafTensorComparison_naturality_left f v B)
    (μIso_inv_natural_right := fun A w ↦ sheafTensorComparison_naturality_right f A w)
    (oplax_associativity := fun A B D ↦ (sheafTensorComparison_associator f A B D).symm)
    (oplax_left_unitality := fun M ↦ by
      rw [← cancel_mono (λ_ ((pullbackFunctor f).obj M)).hom, Iso.inv_hom_id, Category.assoc,
        Category.assoc]
      simp only [Iso.symm_inv, sheafTensorComparisonIso_hom]
      rw [← sheafTensorComparison_leftUnitor, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id])
    (oplax_right_unitality := fun M ↦ by
      rw [← cancel_mono (ρ_ ((pullbackFunctor f).obj M)).hom, Iso.inv_hom_id, Category.assoc,
        Category.assoc]
      simp only [Iso.symm_inv, sheafTensorComparisonIso_hom]
      rw [← sheafTensorComparison_rightUnitor, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id])

/-- The functor `f^*` is monoidal. -/
@[instance_reducible]
def monoidal : (pullbackFunctor f).Monoidal :=
  (coreMonoidal f).toMonoidal

end DCAG.PullbackSheafTensor
