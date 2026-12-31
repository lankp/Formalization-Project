/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrictSheafTensorAgree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorUnitors
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence

/-!
# Two monoidal structures on sheaves of modules agree

The monoidal structures `Strict.monoidalCategory` and `monoidalCategorySheafTensor` on sheaves of
modules have the same associator, unitors and tensor products of morphisms.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  (R : Sheaf J CommRingCat.{max u v})

section Unitors

omit [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
/-- `forgetCompRestrictScalarsIdIso` is the identity at each sheaf of modules. -/
private theorem forgetCompRestrictScalarsIdIso_inv_app
    (M : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso R).inv.app M = 𝟙 _ := by
  ext
  rfl

/-- The counits of the two adjunctions of sheafification agree. -/
private theorem sheafificationForgetAdjunction_counit_app
    (M : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).counit.app M =
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction R).counit.app M := by
  rw [← Adjunction.homEquiv_symm_id, DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp,
    forgetCompRestrictScalarsIdIso_inv_app]
  exact (DCAG.SheafOfModules.Tensor.sheafificationAdjunction R).homEquiv_symm_id M

variable (A : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- The two isomorphisms `O ⊗ A ≅ A` agree. -/
private theorem tensorSheafUnitLeftIso_eq_tensorSheafLeftUnitor :
    DCAG.SheafOfModules.tensorSheafUnitLeftIso R.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf R).property A =
      DCAG.SheafOfModules.tensorSheafLeftUnitor R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) A :=
  Iso.ext (congrArg (_ ≫ ·) (sheafificationForgetAdjunction_counit_app R A))

/-- The two isomorphisms `A ⊗ O ≅ A` agree. -/
private theorem tensorSheafUnitRightIso_eq_tensorLeftFunctorObjUnitIso :
    DCAG.SheafOfModules.tensorSheafUnitRightIso R.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf R).property A =
      DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) A :=
  Iso.ext (congrArg (_ ≫ ·) (sheafificationForgetAdjunction_counit_app R A))

/-- The two monoidal structures have the same left unitor. -/
theorem leftUnitor_eq_strict :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A) =
      (@MonoidalCategoryStruct.leftUnitor _ _
        (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)).toMonoidalCategoryStruct A) :=
  ((leftUnitor_sheafTensor_eq_iso R A).trans
    (tensorSheafUnitLeftIso_eq_tensorSheafLeftUnitor R A)).trans
    (DCAG.SheafOfModules.leftUnitor_eq_tensorSheafLeftUnitor R.obj
      (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) A).symm

/-- The two monoidal structures have the same right unitor. -/
theorem rightUnitor_eq_strict :
    (@MonoidalCategoryStruct.rightUnitor _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A) =
      (@MonoidalCategoryStruct.rightUnitor _ _
        (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)).toMonoidalCategoryStruct A) :=
  ((rightUnitor_sheafTensor_eq_iso R A).trans
    (tensorSheafUnitRightIso_eq_tensorLeftFunctorObjUnitIso R A)).trans
    (DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor R.obj
      (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) A).symm

end Unitors

section Data

variable (A B D : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- The isomorphisms with the localized tensor product agree. -/
private theorem tensorObjIso_eq_sheafTensorNatIso_app_app :
    DCAG.SheafOfModules.tensorObjIso R.obj (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)
        A B =
      ((sheafTensorNatIso R).app A).app B :=
  Iso.ext ((DCAG.SheafOfModules.tensorObjIso_hom_eq R.obj
    (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) A B).trans
      (sheafTensorNatIso_hom_app_app R A B).symm)

/-- The two monoidal structures have the same associator. -/
theorem associator_eq_strict :
    (@MonoidalCategoryStruct.associator _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A B D) =
      (@MonoidalCategoryStruct.associator _ _
        (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)).toMonoidalCategoryStruct
        A B D) :=
  by
  apply Iso.ext
  have reseatedFormula := @CategoryTheory.MonoidalCategory.reseat_associator _ _
    (_root_.SheafOfModules.monoidalCategory R) _ _
    (_root_.SheafOfModules.sheafTensorNatIso R)
    (_root_.SheafOfModules.unitIso R) A B D
  have strictFormula := congrArg Iso.hom
    (DCAG.SheafOfModules.Strict.associator_eq R.obj
      (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) A B D)
  simp only [tensorObjIso_eq_sheafTensorNatIso_app_app, Iso.trans_hom, Category.assoc]
    at strictFormula
  refine reseatedFormula.trans ?_
  refine Eq.trans ?_ strictFormula.symm
  simp only [Category.assoc]
  exact (Category.comp_id _).symm

end Data

section Whiskerings

variable {P Q : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}

/-- The two monoidal structures have the same tensor products `A ⊗ g`. -/
theorem whiskerLeft_eq_strict
    (X : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (g : P ⟶ Q) :
    @MonoidalCategoryStruct.whiskerLeft _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct X P Q g =
      @MonoidalCategoryStruct.whiskerLeft _ _
        (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)).toMonoidalCategoryStruct
        X P Q g :=
  (DCAG.SheafOfModules.Strict.whiskerLeft_eq_sheafTensor R X g).symm

/-- The two monoidal structures have the same tensor products `g ⊗ A`. -/
theorem whiskerRight_eq_strict (g : P ⟶ Q)
    (X : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    @MonoidalCategoryStruct.whiskerRight _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct P Q g X =
      @MonoidalCategoryStruct.whiskerRight _ _
        (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)).toMonoidalCategoryStruct
        P Q g X :=
  (DCAG.SheafOfModules.Strict.whiskerRight_eq_sheafTensor R g X).symm

end Whiskerings

section Identity

/-- The data of a monoidal functor on the identity. -/
def idCoreMonoidalStrictToSheafTensor :
    @Functor.CoreMonoidal (DCAG.SheafOfModules.Strict.Mod R) _
      (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) (DCAG.SheafOfModules.Strict.Mod R) _
      (monoidalCategorySheafTensor R) (𝟭 (DCAG.SheafOfModules.Strict.Mod R)) :=
  letI := monoidalCategorySheafTensor R
  have hwr : ∀ (X Y W : DCAG.SheafOfModules.Strict.Mod R) (a : X ⊗ Y ⟶ W),
      𝟙 X ▷ Y ≫ 𝟙 (X ⊗ Y) ≫ a = a := fun _ _ _ _ ↦ by
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
  have hwl : ∀ (X Y W : DCAG.SheafOfModules.Strict.Mod R) (a : X ⊗ Y ⟶ W),
      X ◁ 𝟙 Y ≫ 𝟙 (X ⊗ Y) ≫ a = a := fun _ _ _ _ ↦ by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
  have hwl' : ∀ (X Y W : DCAG.SheafOfModules.Strict.Mod R) (b : W ⟶ X ⊗ Y),
      b ≫ X ◁ 𝟙 Y ≫ 𝟙 (X ⊗ Y) = b := fun _ _ _ _ ↦ by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  @Functor.CoreMonoidal.mk (DCAG.SheafOfModules.Strict.Mod R) _
    (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) (DCAG.SheafOfModules.Strict.Mod R) _
    (monoidalCategorySheafTensor R) (𝟭 (DCAG.SheafOfModules.Strict.Mod R))
    (Iso.refl _) (fun _ _ ↦ Iso.refl _)
    (fun f X' ↦ (Category.comp_id _).trans
      ((whiskerRight_eq_strict R f X').trans (Category.id_comp _).symm))
    (fun X' f ↦ (Category.comp_id _).trans
      ((whiskerLeft_eq_strict R X' f).trans (Category.id_comp _).symm))
    (fun X Y Z ↦ (hwr (X ⊗ Y) Z _ _).trans
      ((congrArg Iso.hom (associator_eq_strict R X Y Z)).symm.trans
        (hwl' X (Y ⊗ Z) _ _).symm))
    (fun X ↦ (congrArg Iso.hom (leftUnitor_eq_strict R X)).trans
      (hwr (𝟙_ (DCAG.SheafOfModules.Strict.Mod R)) X X _).symm)
    (fun X ↦ (congrArg Iso.hom (rightUnitor_eq_strict R X)).trans
      (hwl X (𝟙_ (DCAG.SheafOfModules.Strict.Mod R)) X _).symm)

/-- The identity is a monoidal functor from the first structure to the second. -/
@[instance_reducible]
def idMonoidalStrictToSheafTensor :
    @Functor.Monoidal _ _ (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) _ _
      (monoidalCategorySheafTensor R) (𝟭 _) :=
  @Functor.CoreMonoidal.toMonoidal _ _
    (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) _ _
    (monoidalCategorySheafTensor R) _ (idCoreMonoidalStrictToSheafTensor R)

/-- The identity is a monoidal functor from the second structure to the first. -/
@[instance_reducible]
def idMonoidalSheafTensorToStrict :
    @Functor.Monoidal _ _ (monoidalCategorySheafTensor R) _ _
      (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) (𝟭 _) :=
  @CategoryTheory.Equivalence.inverseMonoidal _ _
    (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) _ _
    (monoidalCategorySheafTensor R) CategoryTheory.Equivalence.refl
    (idMonoidalStrictToSheafTensor R)

end Identity

end SheafOfModules

namespace DCAG.RingedSpace

variable (Z : RingedSpace.{u, u})
  (A : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))

variable {Z}

/-- The two monoidal structures have the same associator. -/
theorem associator_eq_strict
    (A B D : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :
    (@MonoidalCategoryStruct.associator _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf).toMonoidalCategoryStruct A B
        D).hom =
      (@MonoidalCategoryStruct.associator _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory Z).toMonoidalCategoryStruct A B D).hom :=
  congrArg Iso.hom (_root_.SheafOfModules.associator_eq_strict Z.sheaf A B D)

/-- The two monoidal structures have the same tensor products `A ⊗ g`. -/
theorem whiskerLeft_eq_strict
    (A : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))
    {B B' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)}
    (w : B ⟶ B') :
    @MonoidalCategoryStruct.whiskerLeft _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf).toMonoidalCategoryStruct A B
        B' w =
      @MonoidalCategoryStruct.whiskerLeft _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory Z).toMonoidalCategoryStruct A B B' w :=
  (DCAG.SheafOfModules.Strict.whiskerLeft_eq_sheafTensor Z.sheaf A w).symm

/-- The two monoidal structures have the same tensor products `g ⊗ A`. -/
theorem whiskerRight_eq_strict
    {A A' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)}
    (v : A ⟶ A')
    (B : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :
    @MonoidalCategoryStruct.whiskerRight _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf).toMonoidalCategoryStruct A A'
        v B =
      @MonoidalCategoryStruct.whiskerRight _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory Z).toMonoidalCategoryStruct A A' v B :=
  (DCAG.SheafOfModules.Strict.whiskerRight_eq_sheafTensor Z.sheaf v B).symm

end DCAG.RingedSpace
