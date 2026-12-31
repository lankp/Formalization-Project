/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/FreeYonedaSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Sheaf cohomology in degree zero

Let `(C, J)` be a site and `F` a sheaf of abelian groups on it. The free abelian sheaf on the
presheaf that an object `U` represents satisfies `Hom(ℤ[U], F) = F(U)`, naturally in `U` and `F`. So
the presheaf `U ↦ H^0(U, F)` is `F`.

## Main definitions

* `DCAG.Cohomology.FreeYoneda.freeYoneda`: the free abelian sheaf `ℤ[U]`.
* `DCAG.Cohomology.FreeYoneda.sectionsAddEquiv`: the isomorphism `Hom(ℤ[U], F) ≃+ F(U)`.
* `DCAG.Cohomology.FreeYoneda.gen`: the canonical section of `ℤ[U]` over `U`.
* `DCAG.Cohomology.FreeYoneda.extSectionsAddEquiv`: the isomorphism `Ext^0(ℤ[U], F) ≃+ F(U)`.
* `DCAG.Cohomology.FreeYoneda.cohomologyPresheafIsoSections`: the isomorphism between the presheaf
  `U ↦ H^0(U, F)` and `F`.

## Main results

* `DCAG.Cohomology.FreeYoneda.sectionsEquiv_eq_app_gen`: a morphism `ℤ[U] ⟶ F` corresponds to the
  image of the canonical section.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace DCAG.Cohomology.FreeYoneda

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C]

section

variable (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The free abelian sheaf `ℤ[U]` on the presheaf that `U` represents. -/
abbrev freeYoneda : C ⥤ Sheaf J AddCommGrpCat.{v} :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf J _

end

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{v}]

/-- The bijection between morphisms `ℤ[U] ⟶ F` and sections of `F` over `U`. -/
def sectionsEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    ((freeYoneda J).obj U ⟶ F) ≃ ToType (F.obj.obj (op U)) :=
  ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans yonedaEquiv)

/-- The isomorphism of abelian groups `Hom(ℤ[U], F) ≃+ F(U)`. -/
def sectionsAddEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    ((freeYoneda J).obj U ⟶ F) ≃+ ToType (F.obj.obj (op U)) where
  toEquiv := sectionsEquiv U F
  map_add' f g := by
    let q : ((((Functor.whiskeringRight Cᵒᵖ (Type v) AddCommGrpCat.{v}).obj
          AddCommGrpCat.free).obj (yoneda.obj U)) ⟶
        (sheafToPresheaf J AddCommGrpCat.{v}).obj F) → ToType (F.obj.obj (op U)) := fun k ↦
      yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _ k)
    exact congrArg q ((sheafificationAdjunction J AddCommGrpCat.{v}).homAddEquiv_add _ _ f g)

/-- The map underlying `sectionsAddEquiv` is `sectionsEquiv`. -/
theorem sectionsAddEquiv_apply (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (α : (freeYoneda J).obj U ⟶ F) : sectionsAddEquiv U F α = sectionsEquiv U F α :=
  rfl

/-- The canonical section of `ℤ[U]` over `U`. It corresponds to the identity of `ℤ[U]`. -/
def gen (U : C) : ToType (((freeYoneda J).obj U).obj.obj (op U)) :=
  sectionsEquiv U ((freeYoneda J).obj U) (𝟙 _)

/-- The bijection `sectionsEquiv` is natural in the sheaf. -/
theorem sectionsEquiv_naturality (U : C) {F G : Sheaf J AddCommGrpCat.{v}}
    (α : (freeYoneda J).obj U ⟶ F) (β : F ⟶ G) :
    sectionsEquiv U G (α ≫ β) = β.hom.app (op U) (sectionsEquiv U F α) :=
  congrArg (fun k ↦ yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _ k))
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv_naturality_right α β)

/-- A morphism `α : ℤ[U] ⟶ F` corresponds to the image under `α` of the canonical section of
`ℤ[U]`. -/
theorem sectionsEquiv_eq_app_gen (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (α : (freeYoneda J).obj U ⟶ F) :
    sectionsEquiv U F α = α.hom.app (op U) (gen U) :=
  (congrArg (sectionsEquiv U F) (Category.id_comp α).symm).trans
    (sectionsEquiv_naturality U (𝟙 _) α)

/-- The bijection `sectionsEquiv` is natural in the object `U`. -/
theorem sectionsEquiv_naturality_left {U V : C} (h : V ⟶ U) (F : Sheaf J AddCommGrpCat.{v})
    (α : (freeYoneda J).obj U ⟶ F) :
    sectionsEquiv V F ((freeYoneda J).map h ≫ α) = F.obj.map h.op (sectionsEquiv U F α) := by
  dsimp only [sectionsEquiv, Equiv.trans_apply]
  rw [show (freeYoneda J).map h = (presheafToSheaf J AddCommGrpCat.{v}).map
      (((Functor.whiskeringRight Cᵒᵖ (Type v) AddCommGrpCat.{v}).obj
        AddCommGrpCat.free).map (yoneda.map h)) from rfl,
    (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv_naturality_left,
    (AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ h).symm

section Ext

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- Under `Ext^0(B, F) = Hom(B, F)`, the product of a morphism `α : A ⟶ B` with a class is
composition with `α`. -/
theorem addEquiv₀_mk₀_comp {A B : Sheaf J AddCommGrpCat.{v}} {F : Sheaf J AddCommGrpCat.{v}}
    (α : A ⟶ B) (x : Ext.{v} B F 0) :
    Ext.addEquiv₀ ((Ext.mk₀ α).comp x (zero_add 0)) = α ≫ Ext.addEquiv₀ x :=
  (Ext.mk₀_bijective A F).injective (by simp [← Ext.mk₀_comp_mk₀])

/-- The isomorphism `Ext^0(ℤ[U], F) ≃+ F(U)`. -/
def extSectionsAddEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    Ext.{v} ((freeYoneda J).obj U) F 0 ≃+ ToType (F.obj.obj (op U)) :=
  Ext.addEquiv₀.trans (sectionsAddEquiv U F)

/-- The isomorphism `extSectionsAddEquiv` is natural in the object `U`. -/
theorem extSectionsAddEquiv_naturality_left {U V : C} (h : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{v}) (x : Ext.{v} ((freeYoneda J).obj U) F 0) :
    extSectionsAddEquiv V F ((Ext.mk₀ ((freeYoneda J).map h)).comp x (zero_add 0)) =
      F.obj.map h.op (extSectionsAddEquiv U F x) :=
  (congrArg (sectionsEquiv V F) (addEquiv₀_mk₀_comp _ x)).trans
    (sectionsEquiv_naturality_left h F _)

/-- The isomorphism between the presheaf `U ↦ H^0(U, F)` and `F`. -/
def cohomologyPresheafIsoSections (F : Sheaf J AddCommGrpCat.{v}) :
    F.cohomologyPresheaf 0 ≅ (sheafToPresheaf J AddCommGrpCat.{v}).obj F :=
  NatIso.ofComponents (fun U ↦ (extSectionsAddEquiv U.unop F).toAddCommGrpIso)
    (fun {_ _} h ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      ((ConcreteCategory.comp_apply _ _ x).trans
        (extSectionsAddEquiv_naturality_left h.unop F x)).trans
        (ConcreteCategory.comp_apply _ _ x).symm)

/-- Over `U` the isomorphism `cohomologyPresheafIsoSections` is `extSectionsAddEquiv`. -/
theorem cohomologyPresheafIsoSections_hom_app_apply (F : Sheaf J AddCommGrpCat.{v}) (U : C)
    (x : Ext.{v} ((freeYoneda J).obj U) F 0) :
    ((cohomologyPresheafIsoSections F).app (op U)).hom x = extSectionsAddEquiv U F x :=
  rfl

end Ext

end

end DCAG.Cohomology.FreeYoneda

end
