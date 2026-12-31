/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/OnSpaceMonoidalBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections

/-!
# The symmetric monoidal structure on modules over a ringed space

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DCAG.SheafOfModules.OnSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The isomorphisms of the sheafified unit with `O_X`. -/
abbrev localizedUnitIsoType :=
  (DCAG.SheafOfModules.sheafifyFunctor X.presheaf (structureSheafRing X).property).obj
      (𝟙_ (PresheafOfModules.{u}
        (ringPresheaf X.presheaf))) ≅
    SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
      (structureSheafRing X).property)

/-- The localized monoidal structure of such an isomorphism. -/
@[instance_reducible]
def localizedMonoidalOfUnit (e : localizedUnitIsoType X) :
    MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal
    (L := DCAG.SheafOfModules.sheafifyFunctor X.presheaf (structureSheafRing X).property)
    (W := DCAG.SheafOfModules.localIso (J := JX X) X.presheaf) e))

/-- The braiding of the localized monoidal structure. -/
@[instance_reducible]
def localizedBraidedOfUnit (e : localizedUnitIsoType X) :
    @BraidedCategory _ _ (localizedMonoidalOfUnit X e) :=
  inferInstanceAs (BraidedCategory (LocalizedMonoidal
    (L := DCAG.SheafOfModules.sheafifyFunctor X.presheaf (structureSheafRing X).property)
    (W := DCAG.SheafOfModules.localIso (J := JX X) X.presheaf) e))

/-- The localized braiding does not depend on the isomorphism of the units. -/
theorem localizedBraidedOfUnit_congr (e₁ e₂ : localizedUnitIsoType X) (h : e₁ = e₂)
    (A B : SheafOfModules.{u} (structureSheafRing X)) :
    BraidedCategory.braiding (self := localizedBraidedOfUnit X e₁) A B =
      BraidedCategory.braiding (self := localizedBraidedOfUnit X e₂) A B := by
  subst h; rfl

/-- The braiding of `sheafModuleLocalizedMonoidal`. -/
abbrev sheafModuleLocalizedBraided : @BraidedCategory _ _ (sheafModuleLocalizedMonoidal X) :=
  localizedBraidedOfUnit X (sheafModuleUnitIso X)

/-- The two isomorphisms of the sheafified unit with `O_X` agree. -/
theorem sheafModuleUnitIso_eq : sheafModuleUnitIso X =
    DCAG.SheafOfModules.sheafifyUnitIso X.presheaf (structureSheafRing X).property := by
  apply Iso.ext
  change (sheafModuleSheafification X).map (eqToHom rfl) ≫ _ = _
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The inverse of `sheafModuleTensorCompareIso`. -/
private theorem sheafModuleTensorCompareIso_inv (A B : SheafOfModules.{u} (structureSheafRing X)) :
    (sheafModuleTensorCompareIso X A B).inv =
      (DCAG.SheafOfModules.Tensor.sheafificationIso
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).inv.app
          (PresheafOfModules.tensorObj (O := X.presheaf) A.val B.val) ≫
        (sheafModuleLocalizedTensorIso X A B).inv := rfl

/-- `sheafModuleTensorCompareIso` is `tensorObjIso`. -/
theorem sheafModuleTensorCompareIso_eq (A B : SheafOfModules.{u} (structureSheafRing X)) :
    sheafModuleTensorCompareIso X A B =
      DCAG.SheafOfModules.tensorObjIso X.presheaf (structureSheafRing X).property A B :=
  Iso.ext ((Iso.inv_eq_inv _ _).mp (by
    rw [sheafModuleTensorCompareIso_inv,
      DCAG.SheafOfModules.tensorObjIso_inv_eq X.presheaf (structureSheafRing X).property A B]
    rfl))

/-- The braidings of the two localized structures agree. -/
theorem sheafModuleLocalizedBraiding_eq (A B : SheafOfModules.{u} (structureSheafRing X)) :
    BraidedCategory.braiding (self := sheafModuleLocalizedBraided X) A B =
      BraidedCategory.braiding
        (self := DCAG.SheafOfModules.braidedCategory X.presheaf
          (structureSheafRing X).property) A B :=
  localizedBraidedOfUnit_congr X _ _ (sheafModuleUnitIso_eq X) A B

/-- `sheafModuleTensorCompareIso` respects the braidings. -/
theorem compareIso_hom_comp_tensorSheafBraiding
    (A B : SheafOfModules.{u} (structureSheafRing X)) :
    (sheafModuleTensorCompareIso X A B).hom ≫
        (DCAG.SheafOfModules.tensorSheafBraiding X.presheaf (structureSheafRing X).property
          A B).hom =
      (BraidedCategory.braiding (self := sheafModuleLocalizedBraided X) A B).hom ≫
        (sheafModuleTensorCompareIso X B A).hom := by
  rw [sheafModuleTensorCompareIso_eq, sheafModuleTensorCompareIso_eq,
    sheafModuleLocalizedBraiding_eq]
  exact (DCAG.SheafOfModules.braiding_hom_eq X.presheaf (structureSheafRing X).property
    A B).symm

section Braided

attribute [local instance] monoidal sheafModuleToLocalizedMonoidal

/-- The functor to the localized monoidal category is faithful. -/
theorem sheafModuleToLocalized_faithful : (sheafModuleToLocalized X).Faithful := ⟨fun h ↦ h⟩

attribute [local instance] sheafModuleToLocalized_faithful

/-- The monoidal structure on sheaves of modules is braided. -/
@[instance_reducible]
def braided : @BraidedCategory _ _ (monoidal X) :=
  letI : BraidedCategory (localizedSheafModules X) := sheafModuleLocalizedBraided X
  BraidedCategory.ofFaithful (sheafModuleToLocalized X)
    (fun A B ↦ DCAG.SheafOfModules.tensorSheafBraiding X.presheaf
      (structureSheafRing X).property A B)
    (fun A B ↦ compareIso_hom_comp_tensorSheafBraiding X A B)

/-- The braiding of `braided` is `tensorSheafBraiding`. -/
theorem braiding_eq_tensorSheafBraiding (A B : SheafOfModules.{u} (structureSheafRing X)) :
    BraidedCategory.braiding (self := braided X) A B =
      DCAG.SheafOfModules.tensorSheafBraiding X.presheaf (structureSheafRing X).property A B :=
  rfl

/-- The braiding is a symmetry. -/
theorem braiding_symmetry (A B : SheafOfModules.{u} (structureSheafRing X)) :
    (BraidedCategory.braiding (self := braided X) A B).hom ≫
        (BraidedCategory.braiding (self := braided X) B A).hom = 𝟙 _ :=
  congrArg Iso.hom (DCAG.SheafOfModules.tensorSheafBraiding_trans_self X.presheaf
    (structureSheafRing X).property A B)

/-- The associator in terms of the localized one. -/
theorem associator_hom_eq (A B C : SheafOfModules.{u} (structureSheafRing X)) :
    (α_ A B C).hom =
      (sheafModuleTensorCompareIso X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A)).obj (B))) C).inv ≫
        MonoidalCategoryStruct.whiskerRight
            (self := (sheafModuleLocalizedMonoidal X).toMonoidalCategoryStruct)
            (sheafModuleTensorCompareIso X A B).inv C ≫
          (MonoidalCategoryStruct.associator
                (self := (sheafModuleLocalizedMonoidal X).toMonoidalCategoryStruct) A B C).hom ≫
            MonoidalCategoryStruct.whiskerLeft
                (self := (sheafModuleLocalizedMonoidal X).toMonoidalCategoryStruct) A
                (sheafModuleTensorCompareIso X B C).hom ≫
              (sheafModuleTensorCompareIso X A
                ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (B)).obj (C)))).hom :=
  Functor.Monoidal.map_associator (sheafModuleToLocalized X) A B C

/-- `A ⊗ f` in terms of the localized tensor product. -/
theorem whiskerLeft_eq (A : SheafOfModules.{u} (structureSheafRing X))
    {B₁ B₂ : SheafOfModules.{u} (structureSheafRing X)} (f : B₁ ⟶ B₂) :
    A ◁ f =
      (sheafModuleTensorCompareIso X A B₁).inv ≫
        MonoidalCategoryStruct.whiskerLeft
            (self := (sheafModuleLocalizedMonoidal X).toMonoidalCategoryStruct) A f ≫
          (sheafModuleTensorCompareIso X A B₂).hom :=
  Functor.Monoidal.map_whiskerLeft (sheafModuleToLocalized X) A f

/-- `f ⊗ B` in terms of the localized tensor product. -/
theorem whiskerRight_eq {A₁ A₂ : SheafOfModules.{u} (structureSheafRing X)} (f : A₁ ⟶ A₂)
    (B : SheafOfModules.{u} (structureSheafRing X)) :
    f ▷ B =
      (sheafModuleTensorCompareIso X A₁ B).inv ≫
        MonoidalCategoryStruct.whiskerRight
            (self := (sheafModuleLocalizedMonoidal X).toMonoidalCategoryStruct) f B ≫
          (sheafModuleTensorCompareIso X A₂ B).hom :=
  Functor.Monoidal.map_whiskerRight (sheafModuleToLocalized X) f B

end Braided

end DCAG.SheafOfModules.OnSpace
