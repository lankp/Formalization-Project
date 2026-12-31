/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingGeometric/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Ring.TransferInstance
public import SchemeTheory.PropertiesOfSchemes.SectionRingGeometric.Basic
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Global sections as the section ring

## Main definitions

* `DCAG.SectionRingGeometric.homAddEquivOfIso`: Precomposition with an isomorphism, as an additive
  isomorphism of hom groups.
* `DCAG.SectionRingGeometric.sectionsEquivObj`: on a site with a terminal object, the sections of a
  presheaf of modules are the sections over that object.
* `DCAG.SectionRingGeometric.unitHomAddEquiv`: morphisms out of the free rank-one sheaf of modules
  are global sections, additively, on a site with a terminal object.
* `DCAG.SectionRingGeometric.tensorUnitHomAddEquiv`: the carrier comparison.
* `DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv`: `Γ(F, ⊤)` is the group of morphisms out
  of the monoidal unit, for an `𝒪_X`-module on a scheme: the site of opens has `⊤` as a terminal
  object.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public section

universe v₁ u₁ v u w

open CategoryTheory Category MonoidalCategory Limits DCAG.SheafOfModules.TensorSheafification
  Opposite
open TopologicalSpace

open scoped DirectSum

namespace DCAG.SectionRingGeometric

/-- Precomposition with an isomorphism, as an additive isomorphism of hom groups. -/
def homAddEquivOfIso {D : Type u₁} [Category.{v₁} D] [Preadditive D] {A B : D} (e : A ≅ B)
    (F : D) : (A ⟶ F) ≃+ (B ⟶ F) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

section Sections

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- On a site with a terminal object, the sections of a presheaf of modules are the sections over
that object. -/
noncomputable def sectionsEquivObj {T : C} (hT : IsTerminal T) (M : PresheafOfModules.{w} R) :
    M.sections ≃ M.obj (op T) where
  toFun s := s.val (op T)
  invFun m := PresheafOfModules.sectionsMk (fun U ↦ M.map (hT.from U.unop).op m) (by
    intro U V f
    rw [← PresheafOfModules.map_comp_apply]
    exact M.congr_map_apply (Quiver.Hom.unop_inj (hT.hom_ext _ _)) m)
  left_inv s := by
    refine PresheafOfModules.sections_ext _ _ fun U ↦ ?_
    exact PresheafOfModules.sections_property s _
  right_inv m := by
    have h : (hT.from (op T).unop).op = 𝟙 (op T) := Quiver.Hom.unop_inj (hT.hom_ext _ _)
    refine (M.congr_map_apply h m).trans ?_
    exact ConcreteCategory.congr_hom (M.map_id (op T)) m

end Sections

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Morphisms out of the free rank-one sheaf of modules are global sections, additively, on a site
with a terminal object. -/
noncomputable def unitHomAddEquiv {T : C} (hT : IsTerminal T) (F : SheafOfModules.{w} R) :
    (SheafOfModules.unit R ⟶ F) ≃+ F.val.obj (op T) where
  toEquiv := F.unitHomEquiv.trans (sectionsEquivObj hT F.val)
  map_add' _ _ := rfl

end Unit

section TensorUnit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory

/-- The carrier comparison. -/
noncomputable def tensorUnitHomAddEquiv {T : C} (hT : IsTerminal T)
    (F : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    (𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) ⟶ F) ≃+ F.val.obj (op T) :=
  (homAddEquivOfIso (AlgebraicGeometry.SheafOfModules.unitIso 𝒪 h𝒪) F).trans
    (unitHomAddEquiv hT F)

end TensorUnit

/-! ### Schemes -/

section Scheme

open AlgebraicGeometry

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory presheafMonoidalPreadditiveStructure
  sheafifyAdditive tensorLeftAdditive tensorRightAdditive

variable (X : Scheme.{u})

/-- `Γ(F, ⊤)` is the group of morphisms out of the monoidal unit, for an `𝒪_X`-module on a scheme:
the site of opens has `⊤` as a terminal object. -/
noncomputable def schemeGlobalSectionsAddEquiv (F : X.Modules) :
    (𝟙_ X.Modules ⟶ F) ≃+ Γ(F, ⊤) :=
  tensorUnitHomAddEquiv X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)
    isTerminalTop F

end Scheme

end DCAG.SectionRingGeometric
