/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensorBraidingAnyUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraiding

/-!
# The braiding of sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

universe v u w

namespace SheafOfModules.AnyUniverse

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

attribute [local instance] monoidalCategory
  symmetricCategory

/-- The sheafification of presheaves of modules is a braided monoidal functor. -/
@[instance_reducible]
def sheafifyModBraided (R : Sheaf J CommRingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] : (PresheafOfModules.sheafification
    (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
    (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).Braided := by
  letI : (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).IsMonoidal :=
    DCAG.SheafOfModules.isMonoidal_localIso (𝒪 := R.obj)
  exact (inferInstance : (Localization.Monoidal.toMonoidalCategory
    (L := PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
    (W := J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (Iso.refl _)).Braided)

attribute [local instance] sheafifyModBraided

variable (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The isomorphism of the localized tensor product with that of sheaves respects the braidings. -/
@[reassoc]
theorem sheafTensorIso_braiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (sheafTensorIso R M N).hom ≫
        ((PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf (R))
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf (R)).obj))).map
          (((DCAG.SheafOfModules.Tensor.presheafTensorBraiding R).hom.app
            ((forget _).obj M)).app ((forget _).obj N)) =
      (β_ M N).hom ≫ (sheafTensorIso R N M).hom := by
  simp only [sheafTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_inv, μIso_hom,
    Category.assoc, DCAG.SheafOfModules.Tensor.presheafTensorBraiding,
    BraidedCategory.curriedBraidingNatIso, NatIso.ofComponents_hom_app]
  exact braiding_conj_of_laxBraided
      (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
      (counitIso R M) (counitIso R N) (Functor.LaxBraided.braided _ _)

/-- The braiding of sheaves of modules is the sheafification of that of presheaves. -/
theorem sheafTensorObjIso_inv_comp_sheafTensorBraiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso R M N).inv ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding R).hom.app M).app N =
      ((PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf (R))
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf (R)).obj))).map
          (((DCAG.SheafOfModules.Tensor.presheafTensorBraiding R).hom.app
            ((forget _).obj M)).app ((forget _).obj N)) ≫
        (DCAG.SheafOfModules.Tensor.sheafTensorObjIso R N M).inv :=
  ((DCAG.SheafOfModules.Tensor.sheafificationIso R).hom.naturality _).symm

/-- The braiding of the symmetric monoidal structure on sheaves of modules is `sheafTensorBraiding`.
-/
theorem braiding_eq_sheafTensorBraiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (@BraidedCategory.braiding _ _ (monoidalCategorySheafTensor R)
        (symmetricCategorySheafTensor R).toBraidedCategory M N).hom =
      ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding R).hom.app M).app N :=
  (reseatSymmetric_braiding (sheafTensorNatIso R) (unitIso R) M N).trans
    ((Iso.inv_comp_eq _).mpr ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (sheafTensorObjIso_inv_comp_sheafTensorBraiding R M N)).trans
        (sheafTensorIso_braiding_assoc R M N _))).symm)

end SheafOfModules.AnyUniverse
