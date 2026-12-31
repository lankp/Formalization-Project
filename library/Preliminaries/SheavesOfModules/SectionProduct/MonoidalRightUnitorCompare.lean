/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MonoidalRightUnitorCompare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Mathlib.CategoryTheory.Subterminal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MonoidalUnitBridge
public import SchemeTheory.PropertiesOfSchemes.TensorSectionNonvanishing.Basic

/-!
# The unit constraints of the tensor product sheaf, in the localized monoidal structure

## Main results

* `DCAG.AlgebraicGeometry.ThetaMul.tensorIso_eq`: the two comparison isomorphisms between the
  localized tensor product and the tensor product sheaf agree.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace Opposite

universe v u w

attribute [local instance_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-- The two comparison isomorphisms between the localized tensor product and the tensor product
sheaf agree. -/
theorem DCAG.AlgebraicGeometry.ThetaMul.tensorIso_eq
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})
    (h𝒪 : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪))
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    AlgebraicGeometry.SheafOfModules.tensorIso 𝒪 h𝒪 F G =
      DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G := by
  simp only [DCAG.SheafOfModules.tensorObjIso_def,
    DCAG.SheafOfModules.Tensor.sheafificationIso_eq_eqToIso]
  apply Iso.ext
  rfl

namespace AlgebraicGeometry

section MonoidalCompare

/-- Inserting an arrow known to be an identity into a composite. -/
private theorem comp_eq_comp_id_comp {C : Type*} [Category C] {A B D : C} (a : A ⟶ B)
    (i : B ⟶ B) (hi : i = 𝟙 B) (r : B ⟶ D) : a ≫ r = a ≫ i ≫ r := by
  rw [hi, Category.id_comp]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso DCAG.SheafInternalHom.isLocalization_sheafify
  DCAG.SheafInternalHom.monoidalCategory DCAG.SheafInternalHom.sheafifyMonoidal
  DCAG.SheafInternalHom.schemeMonoidalCategory

open DCAG.SectionProduct (hStruct ofUnitHom)
open DCAG.SheafOfModules (tensorObjIso sheafifyWhiskerLeft)
open DCAG.SheafOfModules.Invertible (tensorProductRightUnitor)

section Unitors

open DCAG.SheafOfModules.TensorSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The two localized monoidal structures on sheaves of `𝒪`-modules have the same left unitor up to
the comparison of their units. -/
theorem leftUnitor_sheafOfModulesMonoidal_hom
    (M : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    (@MonoidalCategoryStruct.leftUnitor _ _
      (DCAG.SheafOfModules.monoidalCategory 𝒪 h𝒪).toMonoidalCategoryStruct M).hom
      = (AlgebraicGeometry.SheafOfModules.unitIso 𝒪 h𝒪).inv ▷ M ≫ (λ_ M).hom := by
  exact comp_eq_comp_id_comp _ _ (MonoidalCategory.id_whiskerRight _ M) _

end Unitors

end MonoidalCompare

end AlgebraicGeometry

end
