/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.Relocalize

/-!
# Sections of the extension along a morphism

Let `a : A ⟶ X` be a morphism of a category `C` and `F` a presheaf on `C/A`. A section over `W` of
the extension `Λ_a F` of `F` to `C/X` is a morphism `ψ : W ⟶ A` with `ψ ≫ a` the structure
morphism of `W` and a section of `F` over `ψ`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeMk`: the section of `Λ_a F` that `ψ` and a section of `F`
  give.
* `CategoryTheory.OverShriek.relocalizeToYoneda`: the morphism `Λ_a F ⟶ h_{A → X}`.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A A' : C} (a : A ⟶ X) (m : A' ⟶ A)
  (F : (Over A)ᵒᵖ ⥤ Type v)

/-- The section of `Λ_a F` over `W` that a morphism `ψ : W ⟶ A` with `ψ ≫ a = W.hom` and a section
of `F` over `ψ` give. -/
def relocalizeMk {W : (Over X)ᵒᵖ} (ψ : (unop W).left ⟶ A) (s : F.obj (op (Over.mk ψ)))
    (h : ψ ≫ a = (unop W).hom) : ((relocalizePresheafFunctor a).obj F).obj W :=
  ⟨⟨ψ, s⟩, h⟩

/-- The morphism `ψ : W ⟶ A` of a section of `Λ_a F` over `W` has `ψ ≫ a = W.hom`. -/
theorem relocalizeFactors {W : (Over X)ᵒᵖ} (x : ((relocalizePresheafFunctor a).obj F).obj W) :
    x.1.1 ≫ a = (unop W).hom :=
  x.2

/-- The morphism `Λ_a F ⟶ h_{A → X}` that sends a section to its morphism to `A`. -/
def relocalizeToYoneda : (relocalizePresheafFunctor a).obj F ⟶ yoneda.obj (Over.mk a) where
  app W := ↾fun x ↦ Over.homMk x.1.1 x.2
  naturality _ _ _ := by
    ext x
    exact Over.OverMorphism.ext rfl

/-- The morphism `Λ_a F ⟶ h_{A → X}` sends a section to its morphism to `A`. -/
@[simp]
theorem relocalizeToYoneda_app_apply {W : (Over X)ᵒᵖ}
    (x : ((relocalizePresheafFunctor a).obj F).obj W) :
    (relocalizeToYoneda a F).app W x = Over.homMk x.1.1 x.2 :=
  rfl

end CategoryTheory.OverShriek
