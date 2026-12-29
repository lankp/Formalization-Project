/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MonoidalRightUnitorCompare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MonoidalUnitBridge
public import SchemeTheory.PropertiesOfSchemes.TensorSectionNonvanishing.Basic

/-!
# The unit constraints of the tensor product sheaf, in the localized monoidal structure

Let `X` be a scheme. Multiplication by a global section of an `𝒪_X`-module `L` in the second
factor can be written in two ways, and they use different right unit constraints:

* with the *fixed* unit constraint of the tensor product sheaf,
  `DCAG.SheafOfModules.Invertible.tensorProductRightUnitor`, whose unit object is Mathlib's
  `SheafOfModules.unit X.ringCatSheaf`;
* with the right unitor of the *localized* monoidal structure
  `DCAG.SheafInternalHom.schemeMonoidalCategory`, whose unit object is the sheafification of
  the presheaf unit, and which is the spelling
  `DCAG.TensorSectionNonvanishing.mulRight` — hence clause 2 of [Stacks, Tag 01CY] — is
  stated at.

This file identifies the two, so that a statement written with the fixed unit constraint can be
fed to the monicity criterion stated with the localized one.

## Main results

* `AlgebraicGeometry.leftUnitor_sheafOfModulesMonoidal_hom` and
  `AlgebraicGeometry.rightUnitor_sheafOfModulesMonoidal_hom`: the two localized monoidal
  structures on sheaves of modules have the same unitors up to the comparison of their units.
  The unitors are the only place the two structures differ, so these are what carries a
  statement about one of them to the other.

## Implementation notes

Every proof here is a term or a rewrite behind a helper lemma: a goal mentioning both unit
objects at once is not type-correct at the reducible transparency `rw` checks its motive at,
which is why the two private lemmas `comp_eq_comp_id_comp` and `comp_reassoc_of_eq` exist.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace Opposite

universe v u w

attribute [local instance_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-- **The two comparison isomorphisms between the localized tensor product and the tensor product
sheaf of Stacks Tag 01CA agree.** `AlgebraicGeometry.SheafOfModules.tensorIso` is a component of
the comparison natural isomorphism `DCAG.SheafInternalHom.tensorLeftIso`, and
`DCAG.SheafOfModules.tensorObjIso` is the monoidality isomorphism of sheafification read at a
pair of sheaves. The comparison of Mathlib's sheafification with the sealed one is the `eqToIso`
of `DCAG.SheafOfModules.Tensor.sheafification_def` in the first and
`DCAG.SheafOfModules.Tensor.sheafificationIso` in the body
`DCAG.SheafOfModules.tensorObjIso_def` of the second; once
`DCAG.SheafOfModules.Tensor.sheafificationIso_eq_eqToIso`
identifies the two, their forward maps agree by `rfl`, so the isomorphisms agree. -/
theorem DCAG.AlgebraicGeometry.ThetaMul.tensorIso_eq
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})
    (h𝒪 : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪))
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

/-- Inserting an arrow known to be an identity into a composite. Isolated as a lemma because the
goal below mentions two monoidal structures at once and is not type-correct at the transparency
`rw` checks its motive at. -/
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
  (h𝒪 : Presheaf.IsSheaf J (structureRingPresheaf 𝒪))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **The two localized monoidal structures on sheaves of `𝒪`-modules have the same left unitor
up to the comparison of their units.** `DCAG.SheafOfModules.monoidalCategory` and
`DCAG.SheafInternalHom.monoidalCategory` localize the same monoidal structure on presheaves of
modules along the same sheafification; they differ only in the chosen unit object, the first
taking `SheafOfModules.unit` and the second the sheafification of the presheaf unit. The left
unitor of a localized monoidal structure is whiskering by the inverse of that choice followed by
a factor that does not depend on it, so the two unitors differ by
`AlgebraicGeometry.SheafOfModules.unitIso` whiskered into the first variable. -/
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
