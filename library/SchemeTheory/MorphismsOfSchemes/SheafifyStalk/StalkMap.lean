/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafifyStalk/StalkMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# Stalks of inverse images and stalk maps

Let `f : X ⟶ Y` be a continuous map, `F` a sheaf on `Y`, `G` a sheaf on `X`, and `φ : f⁻¹F ⟶ G` a
morphism with adjoint `ψ : F ⟶ f_* G`. Under the isomorphism `(f⁻¹F)_x ≅ F_{f(x)}`, the stalk of `φ`
is the map `F_{f(x)} ⟶ G_x` given by `ψ`. For a morphism of schemes and the structure sheaves this
map is the stalk map.

## Main results

* `DCAG.SheafifyStalk.stalkSheafPullbackIso_inv_comp`: the statement for sheaves.
* `DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso_inv_comp`: the statement for structure
  sheaves.
* `DCAG.SheafifyStalk.stalkMap_hom_eq_comp`: the same for the ring maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v u

noncomputable section

namespace DCAG.SheafifyStalk

section Presheaves

open TopCat.Presheaf

attribute [local implicit_reducible] TopCat.Presheaf.stalk

variable (C : Type u) [Category.{v} C] [HasColimits.{v} C] {X Y : TopCat.{v}}

/-- For a morphism `η : f⁻¹P ⟶ Q` of presheaves, the map `P_{f(x)} ⟶ (f⁻¹P)_x` followed by the stalk
of `η` is the map `P_{f(x)} ⟶ Q_x` given by the adjoint of `η`. -/
public theorem stalkPullbackHom_comp (f : X ⟶ Y) {P : Y.Presheaf C} {Q : X.Presheaf C}
    (η : (TopCat.Presheaf.pullback C f).obj P ⟶ Q) (x : X) :
    stalkPullbackHom C f P x ≫ (stalkFunctor C x).map η =
      (stalkFunctor C (f x)).map
          ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).homEquiv P Q η) ≫
        TopCat.Presheaf.stalkPushforward C f Q x := by
  rw [stalkPullbackHom, Category.assoc, ← stalkPushforward_naturality C f η x,
    Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]

end Presheaves

section SheafUnit

variable {X Y : TopCat.{v}} (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{v} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The isomorphism between the inverse image of sheaves and the sheafification of the inverse image
of presheaves is the one between two left adjoints of the direct image. -/
public theorem pullbackIso_eq_leftAdjointUniq (f : X ⟶ Y) :
    TopCat.Sheaf.pullbackIso A f =
      Adjunction.leftAdjointUniq (TopCat.Sheaf.pullbackPushforwardAdjunction A f)
        (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) A
          (Opens.grothendieckTopology (Y : Type v)) (Opens.grothendieckTopology (X : Type v))) :=
  rfl

omit [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] in
/-- Presheaves have left Kan extensions along the inverse image of opens, computed pointwise. -/
private theorem hasLeftKanExtension_opensMap_op (f : X ⟶ Y) (F : (Opens Y)ᵒᵖ ⥤ A) :
    (Opens.map f).op.HasLeftKanExtension F :=
  have : (Opens.map f).op.HasPointwiseLeftKanExtension F := fun _ ↦ inferInstance
  .mk _ (Functor.pointwiseLeftKanExtensionUnit _ F)

/-- The unit of the adjunction for the sheafified inverse image is the unit for presheaves followed
by the morphism to the sheafification. -/
public theorem sheafPullbackConstruction_unit_hom (f : X ⟶ Y) (F : TopCat.Sheaf A Y) :
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) A
        (Opens.grothendieckTopology (Y : Type v))
        (Opens.grothendieckTopology (X : Type v))).unit.app F).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction A f).unit.app F.presheaf ≫
        (TopCat.Presheaf.pushforward A f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : Type v))
            ((TopCat.Presheaf.pullback A f).obj F.presheaf)) := by
  have := hasLeftKanExtension_opensMap_op A f
  refine (Adjunction.map_restrictFullyFaithful_unit_app
    (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) A
      (Opens.grothendieckTopology (Y : Type v)) (Opens.grothendieckTopology (X : Type v)))
    (R := (Opens.map f).sheafPushforwardContinuous A
      (Opens.grothendieckTopology (Y : Type v)) (Opens.grothendieckTopology (X : Type v)))
    (((Opens.map f).op.lanAdjunction A).comp
      (sheafificationAdjunction (Opens.grothendieckTopology (X : Type v)) A))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (Y : Type v)) A)
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) F).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.comp_id _).trans ?_
  refine (Category.comp_id _).trans ?_
  exact Adjunction.comp_unit_app _ _ _

/-- The unit of the adjunction between inverse and direct image of sheaves is, on presheaves, the
unit for presheaves followed by the morphism to the sheafification and its isomorphism with the
inverse image of sheaves. -/
public theorem sheafPullbackPushforwardAdjunction_unit_hom (f : X ⟶ Y) (F : TopCat.Sheaf A Y) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction A f).unit.app F.presheaf ≫
        (TopCat.Presheaf.pushforward A f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : Type v))
              ((TopCat.Presheaf.pullback A f).obj F.presheaf) ≫
            ((TopCat.Sheaf.pullbackIso A f).inv.app F).hom) := by
  have := hasLeftKanExtension_opensMap_op A f
  have key : (TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F ≫
      (TopCat.Sheaf.pushforward A f).map ((TopCat.Sheaf.pullbackIso A f).hom.app F) =
        (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) A
          (Opens.grothendieckTopology (Y : Type v))
          (Opens.grothendieckTopology (X : Type v))).unit.app F := by
    rw [pullbackIso_eq_leftAdjointUniq]
    exact Adjunction.unit_leftAdjointUniq_hom_app _ _ F
  have hsheaf : (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) A
        (Opens.grothendieckTopology (Y : Type v))
        (Opens.grothendieckTopology (X : Type v))).unit.app F ≫
      (TopCat.Sheaf.pushforward A f).map ((TopCat.Sheaf.pullbackIso A f).inv.app F) =
        (TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F := by
    refine (congrArg (fun z => z ≫ (TopCat.Sheaf.pushforward A f).map
      ((TopCat.Sheaf.pullbackIso A f).inv.app F)) key).symm.trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg
      (fun z => (TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F ≫ z)
      ((TopCat.Sheaf.pushforward A f).mapIso
        ((TopCat.Sheaf.pullbackIso A f).app F)).hom_inv_id).trans ?_
    exact Category.comp_id _
  refine (congrArg (fun z => z.hom) hsheaf.symm).trans ?_
  refine (congrArg (fun z => z ≫ (TopCat.Presheaf.pushforward A f).map
    (((TopCat.Sheaf.pullbackIso A f).inv.app F).hom))
      (sheafPullbackConstruction_unit_hom A f F)).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg
      (fun z => (TopCat.Presheaf.pullbackPushforwardAdjunction A f).unit.app F.presheaf ≫ z)
      (CategoryTheory.Functor.map_comp _ _ _).symm)

end SheafUnit

section SheafPullback

open TopCat.Presheaf

attribute [local implicit_reducible] TopCat.Presheaf.stalk

variable {X Y : TopCat.{v}} (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{v} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The inverse of `(f⁻¹F)_x ≅ F_{f(x)}` is the map `F_{f(x)} ⟶ (f⁻¹F)_x` given by the unit `F ⟶ f_*
f⁻¹F`. -/
public theorem stalkSheafPullbackIso_inv_eq (f : X ⟶ Y) (F : TopCat.Sheaf A Y) (x : X) :
    (stalkSheafPullbackIso A f F x).inv =
      (stalkFunctor A (f x)).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F).hom ≫
        TopCat.Presheaf.stalkPushforward A f
          ((TopCat.Sheaf.pullback A f).obj F).presheaf x := by
  refine (stalkSheafPullbackIso_inv A f F x).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z => stalkPullbackHom A f F.presheaf x ≫ z)
    (CategoryTheory.Functor.map_comp (stalkFunctor A x)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : Type v))
        ((TopCat.Presheaf.pullback A f).obj F.presheaf))
      ((TopCat.Sheaf.pullbackIso A f).inv.app F).hom).symm).trans ?_
  refine (stalkPullbackHom_comp A f _ x).trans ?_
  exact congrArg
    (fun z => (stalkFunctor A (f x)).map z ≫
      TopCat.Presheaf.stalkPushforward A f ((TopCat.Sheaf.pullback A f).obj F).presheaf x)
    ((Adjunction.homEquiv_unit _ _ _ _).trans
      (sheafPullbackPushforwardAdjunction_unit_hom A f F).symm)

/-- For a morphism `φ : f⁻¹F ⟶ G` of sheaves, the isomorphism `F_{f(x)} ≅ (f⁻¹F)_x` followed by the
stalk of `φ` is the map `F_{f(x)} ⟶ G_x` given by the adjoint of `φ`. -/
public theorem stalkSheafPullbackIso_inv_comp (f : X ⟶ Y) {F : TopCat.Sheaf A Y}
    {G : TopCat.Sheaf A X} (φ : (TopCat.Sheaf.pullback A f).obj F ⟶ G) (x : X) :
    (stalkSheafPullbackIso A f F x).inv ≫ (stalkFunctor A x).map φ.hom =
      (stalkFunctor A (f x)).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).homEquiv F G φ).hom ≫
        TopCat.Presheaf.stalkPushforward A f G.presheaf x := by
  refine (congrArg (fun z => z ≫ (stalkFunctor A x).map φ.hom)
    (stalkSheafPullbackIso_inv_eq A f F x)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z => (stalkFunctor A (f x)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F).hom ≫ z)
    (stalkPushforward_naturality A f φ.hom x).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ TopCat.Presheaf.stalkPushforward A f G.presheaf x)
    (CategoryTheory.Functor.map_comp (stalkFunctor A (f x))
      ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F).hom
      ((TopCat.Presheaf.pushforward A f).map φ.hom)).symm).trans ?_
  refine congrArg
    (fun z => (stalkFunctor A (f x)).map z ≫
      TopCat.Presheaf.stalkPushforward A f G.presheaf x) ?_
  exact congrArg (fun w => InducedCategory.Hom.hom w)
    (Adjunction.homEquiv_unit (TopCat.Sheaf.pullbackPushforwardAdjunction A f) F G φ).symm

end SheafPullback

section Schemes

open TopCat.Presheaf

attribute [local implicit_reducible] TopCat.Presheaf.stalk

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- For a morphism of schemes `g`, the isomorphism `𝒪_{S,g(t)} ≅ (g⁻¹𝒪_S)_t` followed by the stalk
of `g⁻¹𝒪_S ⟶ 𝒪_T` is the stalk map of `g`. -/
public theorem stalkInverseImageStructureSheafIso_inv_comp (t : T) :
    (stalkInverseImageStructureSheafIso g t).inv ≫
        (stalkFunctor CommRingCat.{u} t).map
          (AlgebraicGeometry.inverseImageStructureMap g).hom =
      g.stalkMap t := by
  have h := stalkSheafPullbackIso_inv_comp CommRingCat.{u} g.base
    (AlgebraicGeometry.inverseImageStructureMap g) t
  rw [show (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).homEquiv
      S.sheaf T.sheaf (AlgebraicGeometry.inverseImageStructureMap g) = ⟨g.c⟩ from
    Equiv.apply_symm_apply _ _] at h
  exact h

/-- For a morphism of schemes `g`, the isomorphism `(g⁻¹𝒪_S)_t ≅ 𝒪_{S,g(t)}` followed by the stalk
map of `g` is the stalk of `g⁻¹𝒪_S ⟶ 𝒪_T`. -/
public theorem stalkInverseImageStructureSheafIso_hom_comp_stalkMap (t : T) :
    (stalkInverseImageStructureSheafIso g t).hom ≫ g.stalkMap t =
      (stalkFunctor CommRingCat.{u} t).map
        (AlgebraicGeometry.inverseImageStructureMap g).hom := by
  refine (congrArg (fun z => (stalkInverseImageStructureSheafIso g t).hom ≫ z)
    (stalkInverseImageStructureSheafIso_inv_comp g t).symm).trans ?_
  exact Iso.hom_inv_id_assoc _ _

/-- The ring map `𝒪_{S,g(t)} → 𝒪_{T,t}` is the composite of the isomorphism `𝒪_{S,g(t)} ≅
(g⁻¹𝒪_S)_t` and the stalk of `g⁻¹𝒪_S ⟶ 𝒪_T`. -/
public theorem stalkMap_hom_eq_comp (t : T) :
    (g.stalkMap t).hom =
      ((stalkFunctor CommRingCat.{u} t).map
          (AlgebraicGeometry.inverseImageStructureMap g).hom).hom.comp
        (stalkInverseImageStructureSheafIso g t).inv.hom :=
  congrArg CommRingCat.Hom.hom (stalkInverseImageStructureSheafIso_inv_comp g t).symm

end Schemes

end DCAG.SheafifyStalk

end

end
