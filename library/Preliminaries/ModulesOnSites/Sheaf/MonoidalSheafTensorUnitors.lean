/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensorUnitors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorUnitSections

/-!
# The unitors of the tensor product of sheaves of modules

The unitors of the monoidal structure on sheaves of modules are the isomorphisms `A ⊗ O ≅ A` and `O
⊗ A ≅ A`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

universe v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v}) [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] monoidalCategory

/-! ### The localized unitors at a sheafified presheaf of modules -/

/-- The right unitor of the localized structure at the sheafification of `P`. -/
theorem rightUnitor_sheafifyMod
    (P : PresheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    (ρ_ ((PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj P)).hom =
      μ (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) P (𝟙_ _) ≫
        (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map (ρ_ P).hom :=
  (right_unitality _ P).trans
    (by rw [show _ ◁ ε _ = 𝟙 _ from MonoidalCategory.whiskerLeft_id _ _, Category.id_comp])

/-- `rightUnitor_sheafifyMod` followed by a morphism. -/
theorem rightUnitor_sheafifyMod_comp
    (P : PresheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
    {W : SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (g : (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj P ⟶ W) :
    (ρ_ ((PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj P)).hom ≫ g =
      μ (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) P (𝟙_ _) ≫
        (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map (ρ_ P).hom ≫ g :=
  by rw [rightUnitor_sheafifyMod, Category.assoc]

/-- The left unitor of the localized structure at the sheafification of `P`. -/
theorem leftUnitor_sheafifyMod
    (P : PresheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    (λ_ ((PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj P)).hom =
      μ (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (𝟙_ _) P ≫
        (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map (λ_ P).hom :=
  (left_unitality _ P).trans
    (by rw [show ε _ ▷ _ = 𝟙 _ from MonoidalCategory.id_whiskerRight _ _, Category.id_comp])

/-- `leftUnitor_sheafifyMod` followed by a morphism. -/
theorem leftUnitor_sheafifyMod_comp
    (P : PresheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
    {W : SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (g : (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj P ⟶ W) :
    (λ_ ((PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj P)).hom ≫ g =
      μ (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (𝟙_ _) P ≫
        (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map (λ_ P).hom ≫ g :=
  by rw [leftUnitor_sheafifyMod, Category.assoc]

/-! ### The comparison isomorphism at the unit -/

variable (A : SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- The isomorphism of the two tensor products `A ⊗ O`. -/
theorem sheafTensorIso_unitRight_hom :
    (sheafTensorIso R A (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).hom =
      (counitIso R A).inv ▷ unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ≫
          (PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
              ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ◁ (unitIso R).inv ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
            (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) :=
  rfl

/-- The isomorphism of the two tensor products `O ⊗ A`. -/
theorem sheafTensorIso_unitLeft_hom :
    (sheafTensorIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) A).hom =
      (counitIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).inv ▷ A ≫
          (PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
              ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
                (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) ◁ (counitIso R A).inv ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
            (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)))
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) :=
  rfl

/-- The counit at `A`, followed by the isomorphism of the two tensor products `A ⊗ O`. -/
theorem counit_whiskerRight_comp_sheafTensorIso :
    (counitIso R A).hom ▷ unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ≫
        (sheafTensorIso R A (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).hom =
      (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ◁ (unitIso R).inv ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
            (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) := by
  rw [sheafTensorIso_unitRight_hom, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]

/-- `counit_whiskerRight_comp_sheafTensorIso` followed by a morphism. -/
theorem counit_whiskerRight_comp_sheafTensorIso_comp
    {W : SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (g : (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A ⊗
        (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
          (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) ⟶ W) :
    (counitIso R A).hom ▷ unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ≫
        (sheafTensorIso R A (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).hom ≫ g =
      (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ◁ (unitIso R).inv ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
              (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (counit_whiskerRight_comp_sheafTensorIso R A)).trans (Category.assoc _ _ _))

/-- The counit at `A`, followed by the isomorphism of the two tensor products `O ⊗ A`. -/
theorem counit_whiskerLeft_comp_sheafTensorIso :
    unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ◁ (counitIso R A).hom ≫
        (sheafTensorIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) A).hom =
      (counitIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).inv ▷
            (PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
              ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
            (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)))
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) := by
  rw [sheafTensorIso_unitLeft_hom, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- `counit_whiskerLeft_comp_sheafTensorIso` followed by a morphism. -/
theorem counit_whiskerLeft_comp_sheafTensorIso_comp
    {W : SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (g : (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
          (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) ⊗
        (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ⟶ W) :
    unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ◁ (counitIso R A).hom ≫
        (sheafTensorIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) A).hom ≫ g =
      (counitIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).inv ▷
            (PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
              ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
              (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)))
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (counit_whiskerLeft_comp_sheafTensorIso R A)).trans (Category.assoc _ _ _))

/-! ### The counit of the sealed sheafification -/

omit [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
/-- `forgetCompRestrictScalarsIdIso` is the identity at each sheaf of modules. -/
private lemma forgetCompRestrictScalarsIdIso_inv_app :
    (DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso R).inv.app A =
      𝟙 ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) :=
  rfl

/-- The counits of the two adjunctions of sheafification agree. -/
private lemma sheafificationForgetAdjunction_counit_app :
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).counit.app A =
      (DCAG.SheafOfModules.Tensor.sheafification R).map
          ((DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso R).inv.app A) ≫
        (DCAG.SheafOfModules.Tensor.sheafificationAdjunction R).counit.app A := by
  rw [← Adjunction.homEquiv_symm_id, DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp, Adjunction.homEquiv_counit]

/-- The isomorphism of the two sheafifications respects the counits. -/
theorem sheafificationIso_hom_app_comp_sheafificationCounitIso_hom :
    (DCAG.SheafOfModules.Tensor.sheafificationIso R).hom.app
          ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ≫
        (DCAG.SheafOfModules.sheafificationCounitIso R A).hom =
      (counitIso R A).hom := by
  rw [DCAG.SheafOfModules.sheafificationCounitIso, Iso.app_hom, asIso_hom,
    sheafificationForgetAdjunction_counit_app, ← NatTrans.naturality_assoc,
    DCAG.SheafOfModules.Tensor.sheafificationIso, Adjunction.leftAdjointUniq_hom_app_counit,
    forgetCompRestrictScalarsIdIso_inv_app]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- The isomorphism `A ⊗ O ≅ A` is the sheafification of that of presheaves. -/
theorem sheafTensorObjIso_inv_comp_tensorSheafUnitRightIso_hom :
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso R A
          (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).inv ≫
        (DCAG.SheafOfModules.tensorSheafUnitRightIso R.obj
          (DCAG.SheafOfModules.Tensor.ringSheaf R).property A).hom =
      (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
          (ρ_ ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)).hom ≫
        (counitIso R A).hom :=
  (NatTrans.naturality_assoc (DCAG.SheafOfModules.Tensor.sheafificationIso R).hom
      (ρ_ ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)).hom _).symm.trans
    (congrArg (_ ≫ ·) (sheafificationIso_hom_app_comp_sheafificationCounitIso_hom R A))

/-- The isomorphism `O ⊗ A ≅ A` is the sheafification of that of presheaves. -/
theorem sheafTensorObjIso_inv_comp_tensorSheafUnitLeftIso_hom :
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso R
          (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) A).inv ≫
        (DCAG.SheafOfModules.tensorSheafUnitLeftIso R.obj
          (DCAG.SheafOfModules.Tensor.ringSheaf R).property A).hom =
      (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
          (λ_ ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)).hom ≫
        (counitIso R A).hom :=
  (NatTrans.naturality_assoc (DCAG.SheafOfModules.Tensor.sheafificationIso R).hom
      (λ_ ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)).hom _).symm.trans
    (congrArg (_ ≫ ·) (sheafificationIso_hom_app_comp_sheafificationCounitIso_hom R A))

/-! ### The re-seated unitors -/

/-- The right unitor of the localized structure at `A` is the sheafification of that of presheaves.
-/
theorem counit_whiskerRight_comp_rightUnitor :
    (counitIso R A).hom ▷ unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ≫
        (𝟙 A ⊗ₘ (unitIso R).inv) ≫ (ρ_ A).hom =
      (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ◁ (unitIso R).inv ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) (𝟙_ _) ≫
          (PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
              (ρ_ ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)).hom ≫
            (counitIso R A).hom := by
  rw [MonoidalCategory.id_tensorHom, ← whisker_exchange_assoc,
    MonoidalCategory.rightUnitor_naturality, rightUnitor_sheafifyMod_comp]

/-- The left unitor of the localized structure at `A` is the sheafification of that of presheaves.
-/
theorem counit_whiskerLeft_comp_leftUnitor :
    unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ◁ (counitIso R A).hom ≫
        ((unitIso R).inv ⊗ₘ 𝟙 A) ≫ (λ_ A).hom =
      (unitIso R).inv ▷
            (PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
              ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ≫
        μ (PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (𝟙_ _)
            ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A) ≫
          (PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
              (λ_ ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj A)).hom ≫
            (counitIso R A).hom := by
  rw [MonoidalCategory.tensorHom_id, whisker_exchange_assoc,
    MonoidalCategory.leftUnitor_naturality, leftUnitor_sheafifyMod_comp]

/-- The right unitor is the morphism `A ⊗ O ⟶ A`. -/
theorem rightUnitor_sheafTensor_eq :
    (@MonoidalCategoryStruct.rightUnitor _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A).hom =
      (DCAG.SheafOfModules.tensorSheafUnitRightIso R.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf R).property A).hom :=
  (Iso.inv_comp_eq _).mpr
    (((cancel_epi ((counitIso R A).hom ▷ unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).mp
      ((counit_whiskerRight_comp_rightUnitor R A).trans
        (counit_whiskerRight_comp_sheafTensorIso_comp R A _).symm)).trans
      ((congrArg ((sheafTensorIso R A (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).hom ≫ ·)
          (sheafTensorObjIso_inv_comp_tensorSheafUnitRightIso_hom R A).symm).trans
        (Category.assoc _ _ _).symm))

/-- The left unitor is the morphism `O ⊗ A ⟶ A`. -/
theorem leftUnitor_sheafTensor_eq :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A).hom =
      (DCAG.SheafOfModules.tensorSheafUnitLeftIso R.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf R).property A).hom :=
  (Iso.inv_comp_eq _).mpr
    (((cancel_epi (unit (DCAG.SheafOfModules.Tensor.ringSheaf R) ◁ (counitIso R A).hom)).mp
      ((counit_whiskerLeft_comp_leftUnitor R A).trans
        (counit_whiskerLeft_comp_sheafTensorIso_comp R A _).symm)).trans
      ((congrArg ((sheafTensorIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) A).hom ≫ ·)
          (sheafTensorObjIso_inv_comp_tensorSheafUnitLeftIso_hom R A).symm).trans
        (Category.assoc _ _ _).symm))

/-- The right unitor is the isomorphism `A ⊗ O ≅ A`. -/
theorem rightUnitor_sheafTensor_eq_iso :
    (@MonoidalCategoryStruct.rightUnitor _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A) =
      DCAG.SheafOfModules.tensorSheafUnitRightIso R.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf R).property A :=
  Iso.ext (rightUnitor_sheafTensor_eq R A)

/-- The left unitor is the isomorphism `O ⊗ A ≅ A`. -/
theorem leftUnitor_sheafTensor_eq_iso :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A) =
      DCAG.SheafOfModules.tensorSheafUnitLeftIso R.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf R).property A :=
  Iso.ext (leftUnitor_sheafTensor_eq R A)

end SheafOfModules

namespace DCAG.RingedSpace

open AlgebraicGeometry

universe w

variable (Z : RingedSpace.{w, w})
  (A : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf ⟨Z.presheaf, Z.IsSheaf⟩))

/-- The right unitor is the morphism `A ⊗ O ⟶ A`. -/
theorem rightUnitor_sheafTensor_eq :
    (@MonoidalCategoryStruct.rightUnitor _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩).toMonoidalCategoryStruct
        A).hom =
      (tensorSheafUnitRightIso Z A).hom :=
  _root_.SheafOfModules.rightUnitor_sheafTensor_eq ⟨Z.presheaf, Z.IsSheaf⟩ A

/-- The left unitor is the morphism `O ⊗ A ⟶ A`. -/
theorem leftUnitor_sheafTensor_eq :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩).toMonoidalCategoryStruct
        A).hom =
      (tensorSheafUnitLeftIso Z A).hom :=
  _root_.SheafOfModules.leftUnitor_sheafTensor_eq ⟨Z.presheaf, Z.IsSheaf⟩ A

end DCAG.RingedSpace
