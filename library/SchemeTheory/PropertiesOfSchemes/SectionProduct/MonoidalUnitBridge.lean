/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MonoidalUnitBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.BijStalk

/-!
# Morphisms from the structure sheaf and from the monoidal unit

The monoidal unit of the category of modules on a scheme is the sheafification of the structure
sheaf; it is isomorphic to `SheafOfModules.unit`, but not equal by definition.

## Main definitions

* `DCAG.SectionProduct.ofUnitHom`: the morphism from the monoidal unit given by a morphism from the
  structure sheaf.

## Main results

* `DCAG.SectionProduct.app_bijective_ofUnitHom`: it is bijective on sections where the given
  morphism is.
* `DCAG.SectionProduct.bijective_mapFun_mulRight_unitHomEquiv_symm`: multiplication by a section of
  `L`, where `L ⊗ N ≅ 𝒪_X`, is bijective on the stalks near which the section does not vanish.

## Implementation notes

`rw` does not see that a goal with both units is type-correct; the proofs are therefore terms.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory Category AlgebraicGeometry Opposite MonoidalCategory
  DCAG.SheafOfModules.TensorSheafification
open TopologicalSpace

universe u

namespace DCAG.SectionProduct

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-- The morphism from the monoidal unit given by a morphism from the structure sheaf. -/
def ofUnitHom {L : X.Modules}
    (g : (_root_.SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L) : 𝟙_ X.Modules ⟶ L :=
  (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom ≫ g

open DCAG.TensorSectionNonvanishing

/-- An isomorphism of presheaves of modules, given with its inverse, is bijective on sections. -/
theorem app_bijective_of_hom_inv
    {P Q : PresheafOfModules.{u} (structureSheaf X.presheaf (hStruct X)).obj}
    {φ : P ⟶ Q} {φ' : Q ⟶ P} (h1 : φ ≫ φ' = 𝟙 P) (h2 : φ' ≫ φ = 𝟙 Q) (U : X.Opens) :
    Function.Bijective (φ.app (op U)) := by
  have : IsIso φ := ⟨φ', h1, h2⟩
  exact ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ (op U)).map φ)

/-- A composite of two morphisms of presheaves of modules that are bijective on sections over `U` is
bijective on sections over `U`. -/
theorem app_bijective_of_eq_comp
    {P Q R : PresheafOfModules.{u} (structureSheaf X.presheaf (hStruct X)).obj}
    {φ : P ⟶ R} {α : P ⟶ Q} {β : Q ⟶ R} (hφ : φ = α ≫ β) (U : X.Opens)
    (hα : Function.Bijective (α.app (op U))) (hβ : Function.Bijective (β.app (op U))) :
    Function.Bijective (φ.app (op U)) := by
  subst hφ
  rw [PresheafOfModules.comp_app]
  exact hβ.comp hα

/-- If a morphism from the structure sheaf is bijective on sections over `U`, then so is the
corresponding morphism from the monoidal unit. -/
theorem app_bijective_ofUnitHom {L : X.Modules}
    (g : (_root_.SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L) (U : X.Opens)
    (h : Function.Bijective (((forgetFun X).map g).app (op U))) :
    Function.Bijective (((forgetFun X).map (ofUnitHom g)).app (op U)) := by
  have hmap : (forgetFun X).map (ofUnitHom g) = (forgetFun X).map
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom ≫
      (forgetFun X).map g :=
    (forgetFun X).map_comp
      (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom g
  exact app_bijective_of_eq_comp hmap U
    (app_bijective_of_hom_inv ((forgetFun X).mapIso
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X))).hom_inv_id
      ((forgetFun X).mapIso
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X))).inv_hom_id U) h

section Nonvanishing

open DCAG.SheafOfModules
open DCAG.SheafOfModules.TensorStalkRingedSpace

/-- Let `L ⊗ N ≅ 𝒪_X`, and let `s` be a global section of `L` that vanishes nowhere on a
neighbourhood of `x`. Multiplication by `s`, `F ⟶ F ⊗ L`, is bijective on the stalk at `x`. -/
theorem bijective_mapFun_mulRight_unitHomEquiv_symm (F : X.Modules) (L N : X.Modules)
    (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (L)).obj (N)) ≅
        _root_.SheafOfModules.unit _) (s : L.sections)
    {W : X.Opens} {x : X} (hx : x ∈ W)
    (hW : ∀ y ∈ W,
      y ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) L s) :
    Function.Bijective (DCAG.ModuleStalk.mapFun
      (mulRight F (ofUnitHom (L.unitHomEquiv.symm s))) x) :=
  bijective_mapFun_mulRight_of_app_bijective F (ofUnitHom (L.unitHomEquiv.symm s)) hx
    fun U hU ↦ app_bijective_ofUnitHom _ U
      (app_bijective_of_le_nonvanishingLocus L N ψ s hW U hU)

end Nonvanishing

end DCAG.SectionProduct
