/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import TriangulatedCategories.TwoCategory.Transadjunction
import TriangulatedCategories.Basic

/-!
# The 2-category `Trans` of categories with translation

A *category with translation* `(C, T)` is a category with an autoequivalence `T`; a 1-morphism
`(C, T) → (C', T')` is a pair `(F, ξ)` of a functor and an isomorphism `ξ : FT ≅ T'F`; a natural
transformation between 1-morphisms is *transnatural* if it is compatible with these isomorphisms
([GL26, Definition B.1]).

* **The 2-category** ([GL26, Lemma B.2]): categories with translation, their 1-morphisms
  and transnatural transformations form a
  2-category `Trans`, uniquely, such that the forgetful assignment `Trans → Cat` is a
  2-functor.
  - `Trans.TransCat` is the type of objects; `Trans.instBicategory` the bicategory structure;
    `Trans.instStrict` says that it is a *strict* bicategory (Mathlib's
    `Bicategory.Strict`: 1-cell composition is associative and unital on the nose, and the
    associators and unitors are identities);
  - `Trans.forget : StrictPseudofunctor TransCat Cat` is the forgetful 2-functor (a strict
    pseudofunctor in Mathlib's terms);
  - `Trans.forget_map₂_injective`: it is faithful on 2-morphisms;
  - `Trans.CatWithTranslation.existsUnique_twoCellData`: there is exactly one choice of
    identity 2-cells, vertical composition, whiskerings, associators and unitors on these 1-
    and 2-cells which satisfies the axioms of a bicategory (`Trans.TwoCellData.IsBicategory`)
    and which the forgetful map sends to those of `Cat` (`Trans.TwoCellData.IsOverCat`), the
    one of `Trans.instBicategory` (`Trans.TwoCellData.existsUnique_isBicategory_isOverCat` for
    any family of objects).
  The horizontal composite of two transnatural transformations, computed in `Cat`, is transnatural
  (`Trans.IsTransnatural.hcomp`).
* **Adjunctions in `Trans`** ([GL26, Lemma B.4]).  For an adjunction `F ⊣ G` in `Cat` with unit `η`
  and counit `ε` and isomorphisms `ξ : FT ≅ T'F`, `ζ : GT' ≅ TG`, the following are equivalent:
  `ξ` and `ζ⁻¹` are mates; `ε` is transnatural; `η` is transnatural; a square of Hom-sets commutes;
  `(F, ξ) ⊣ (G, ζ)` is an adjunction in the 2-category `Trans` (Mathlib's `Bicategory.Adjunction`)
  with unit `η` and counit `ε`.  This is `Trans.CatWithTranslation.areMates_tfae` for categories
  with translation, `Trans.areMates_tfae` for arbitrary endofunctors. `Trans.isTransAdjunction_iff`
  shows that `Trans.IsTransAdjunction` of `library/TriangulatedCategories/Defs.lean`, that `η` and
  `ε` are transnatural, is equivalent to the last condition.
* **Transadjunctions and transequivalences**, the adjunctions and equivalences in `Trans`
  ([GL26, Definition B.3]): `Trans.CatWithTranslation.Transadjunction`,
  `Trans.CatWithTranslation.Transequivalence` (`Trans.Transadjunction`, `Trans.Transequivalence`
  for arbitrary endofunctors).
* `Trans.CatWithTranslation.existsUnique_isAdjunctionInTrans`: for a 1-morphism `(F, ξ)` and an
  adjunction `F ⊣ G` in `Cat` there is a unique `ζ` for which it is an adjunction in `Trans`.
* **Adjoints and equivalences in `Trans`** ([GL26, Lemma B.5]): a 1-morphism `(F, ξ)` has a right
  (left) adjoint in `Trans` if and only if `F` has one in `Cat`
  (`Trans.CatWithTranslation.isLeftAdjoint_iff`, `Trans.CatWithTranslation.isRightAdjoint_iff`), and
  it is the 1-morphism of a transequivalence if and only if `F` is an equivalence of categories
  (`Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence`).

* The 2-category whose objects have an autoequivalence as translation: `Trans.CatWithTranslation`,
  with
  `Trans.CatWithTranslation.instBicategory`, `instStrict`, `forget` and
  `forget_map₂_injective`; it is the full sub-bicategory of `Trans.instBicategory`.

## Implementation notes
* The objects, 1- and 2-morphisms of `Trans`, its bicategory structure, `CatWithTranslation`,
  `Transadjunction` and `IsAdjunctionInTrans` are defined in
  `TriangulatedCategories.Defs`; this file proves their properties.
* Objects are bundled at fixed universe levels: `TransCat.{v, u}` has underlying category in
  `Cat.{v, u}`.  Accordingly `Trans.areMates_tfae` is stated for categories `C C' : Type u` with
  morphisms in `Type v`; the universe-polymorphic form, with the last condition replaced by
  `Trans.IsTransAdjunction`, is `Trans.areMates_tfae_isTransAdjunction`
  (`library/TriangulatedCategories/TwoCategory/Transadjunction.lean`).
* "Uniquely" is stated with `Trans.TwoCellData`: the 1-cells, their composition and
  identities, and the 2-cells are given, and the remaining data of a
  bicategory (identity 2-cells, vertical composition, whiskerings, associators, unitors) is
  unique among the data satisfying the axioms of a bicategory which the forgetful map sends to
  the corresponding data of `Cat`.  Uniqueness is faithfulness on 2-morphisms
  (`Trans.TwoCellData.eq_ofBicategory`); by the same argument such data satisfies
  the axioms (`Trans.TwoCellData.isBicategory_of_isOverCat`).

## References

* [GL26, Definition B.1, Lemma B.2, Definition B.3, Lemmas B.4 and B.5]
-/

@[expose] public section

universe v u v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.CategoricalPreliminaries

namespace Trans

open CategoryTheory Category Functor Bicategory

/-! ### Transnaturality of the operations of `Cat` -/

section transnat

variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
  {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''}

/-- The identity transformation of a functor `F` is transnatural for every translation isomorphism
of `F`. -/
lemma IsTransnatural.id {F : C ⥤ C'} (ξ : T ⋙ F ≅ F ⋙ T') : IsTransnatural ξ ξ (𝟙 F) := by
  exact isTransnatural_iff.2 fun c ↦ by simp

/-- The vertical composite of two transnatural transformations is transnatural. -/
lemma IsTransnatural.comp {F G H : C ⥤ C'} {ξ : T ⋙ F ≅ F ⋙ T'} {ζ : T ⋙ G ≅ G ⋙ T'}
    {θ : T ⋙ H ≅ H ⋙ T'} {α : F ⟶ G} {β : G ⟶ H} (hα : IsTransnatural ξ ζ α)
    (hβ : IsTransnatural ζ θ β) : IsTransnatural ξ θ (α ≫ β) := by
  refine isTransnatural_iff.2 fun c ↦ ?_
  simp only [NatTrans.comp_app, assoc, T'.map_comp]
  rw [isTransnatural_iff.1 hβ c, reassoc_of% (isTransnatural_iff.1 hα c)]

/-- The whiskering of a transnatural transformation with a 1-morphism `(F, ξ)` on the left is
transnatural. -/
lemma IsTransnatural.whiskerLeft {F : C ⥤ C'} (ξ : T ⋙ F ≅ F ⋙ T') {G H : C' ⥤ C''}
    {ζ : T' ⋙ G ≅ G ⋙ T''} {θ : T' ⋙ H ≅ H ⋙ T''} {β : G ⟶ H} (hβ : IsTransnatural ζ θ β) :
    IsTransnatural (compIso ξ ζ) (compIso ξ θ) (Functor.whiskerLeft F β) := by
  refine isTransnatural_iff.2 fun c ↦ ?_
  simp only [Functor.whiskerLeft_app, compIso_hom_app]
  rw [← β.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [isTransnatural_iff.1 hβ (F.obj c)]
  simp

/-- The whiskering of a transnatural transformation with a 1-morphism `(H, θ)` on the right is
transnatural. -/
lemma IsTransnatural.whiskerRight {F G : C ⥤ C'} {ξ : T ⋙ F ≅ F ⋙ T'}
    {ζ : T ⋙ G ≅ G ⋙ T'} {α : F ⟶ G} (hα : IsTransnatural ξ ζ α) {H : C' ⥤ C''}
    (θ : T' ⋙ H ≅ H ⋙ T'') :
    IsTransnatural (compIso ξ θ) (compIso ζ θ) (Functor.whiskerRight α H) := by
  refine isTransnatural_iff.2 fun c ↦ ?_
  have hn := θ.hom.naturality (α.app c)
  dsimp at hn
  simp only [Functor.whiskerRight_app, compIso_hom_app, assoc]
  rw [← H.map_comp_assoc, isTransnatural_iff.1 hα c, H.map_comp, assoc, hn]

/-- The horizontal composite (computed in `Cat`) of two transnatural transformations is
transnatural: by pasting the two transnaturality squares and the interchange law. -/
lemma IsTransnatural.hcomp {F F' : C ⥤ C'} {ξ : T ⋙ F ≅ F ⋙ T'} {ξ' : T ⋙ F' ≅ F' ⋙ T'}
    {G G' : C' ⥤ C''} {ζ : T' ⋙ G ≅ G ⋙ T''} {ζ' : T' ⋙ G' ≅ G' ⋙ T''}
    {α : F ⟶ F'} {β : G ⟶ G'} (hα : IsTransnatural ξ ξ' α) (hβ : IsTransnatural ζ ζ' β) :
    IsTransnatural (compIso ξ ζ) (compIso ξ' ζ') (NatTrans.hcomp α β) := by
  have h : NatTrans.hcomp α β = Functor.whiskerRight α G ≫ Functor.whiskerLeft F' β := by
    ext c
    simp
  rw [h]
  exact (hα.whiskerRight ζ).comp (IsTransnatural.whiskerLeft ξ' hβ)

end transnat

/-! ### The bicategory -/

/-- Two 2-morphisms of `Trans` are equal if their underlying natural transformations are. -/
@[ext]
lemma hom₂_ext {X Y : TransCat.{v, u}} {f g : X ⟶ Y} {α β : f ⟶ g} (h : α.τ = β.τ) :
    α = β :=
  Hom₂.ext h

/-- The natural transformation underlying the 2-isomorphism of `Trans` given by a transnatural
isomorphism `e` is `e`. -/
@[simp] lemma isoMk_hom_τ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    (he : IsTransnatural f.ξ g.ξ e.hom) : (isoMk e he).hom.τ = e.hom := rfl

/-- The natural transformation underlying the inverse of the 2-isomorphism of `Trans` given by a
transnatural isomorphism `e` is the inverse of `e`. -/
@[simp] lemma isoMk_inv_τ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    (he : IsTransnatural f.ξ g.ξ e.hom) : (isoMk e he).inv.τ = e.inv := rfl

/-- The associator of the underlying functors of three composable 1-morphisms of `Trans` is
transnatural. -/
lemma isTransnatural_associator {W X Y Z : TransCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    IsTransnatural ((f ≫ g) ≫ h).ξ (f ≫ (g ≫ h)).ξ
      (Functor.associator f.F g.F h.F).hom :=
  isTransnatural_iff.2 fun c ↦ by simp

/-- The left unitor of the underlying functor of a 1-morphism of `Trans` is transnatural. -/
lemma isTransnatural_leftUnitor {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    IsTransnatural (𝟙 X ≫ f).ξ f.ξ (Functor.leftUnitor f.F).hom :=
  isTransnatural_iff.2 fun c ↦ by simp

/-- The right unitor of the underlying functor of a 1-morphism of `Trans` is transnatural. -/
lemma isTransnatural_rightUnitor {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    IsTransnatural (f ≫ 𝟙 Y).ξ f.ξ (Functor.rightUnitor f.F).hom :=
  isTransnatural_iff.2 fun c ↦ by simp

/-- The left whiskering in `Trans` is the left whiskering of the underlying natural
transformations. -/
@[simp] lemma whiskerLeft_τ {X Y Z : TransCat.{v, u}} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    (f ◁ η).τ = Functor.whiskerLeft f.F η.τ := rfl

/-- The right whiskering in `Trans` is the right whiskering of the underlying natural
transformations. -/
@[simp] lemma whiskerRight_τ {X Y Z : TransCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    (η ▷ h).τ = Functor.whiskerRight η.τ h.F := rfl

/-- The associator of `Trans` is the associator of the underlying functors. -/
@[simp] lemma associator_hom_τ {W X Y Z : TransCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).hom.τ = (Functor.associator f.F g.F h.F).hom := rfl

/-- The inverse of the associator of `Trans` is the inverse of the associator of the underlying
functors. -/
@[simp] lemma associator_inv_τ {W X Y Z : TransCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).inv.τ = (Functor.associator f.F g.F h.F).inv := rfl

/-- The left unitor of `Trans` is the left unitor of the underlying functor. -/
@[simp] lemma leftUnitor_hom_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).hom.τ = (Functor.leftUnitor f.F).hom := rfl

/-- The inverse of the left unitor of `Trans` is the inverse of the left unitor of the underlying
functor. -/
@[simp] lemma leftUnitor_inv_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).inv.τ = (Functor.leftUnitor f.F).inv := rfl

/-- The right unitor of `Trans` is the right unitor of the underlying functor. -/
@[simp] lemma rightUnitor_hom_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).hom.τ = (Functor.rightUnitor f.F).hom := rfl

/-- The inverse of the right unitor of `Trans` is the inverse of the right unitor of the underlying
functor. -/
@[simp] lemma rightUnitor_inv_τ {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).inv.τ = (Functor.rightUnitor f.F).inv := rfl

/-! ### Strictness -/

/-- Two 1-morphisms `(F, ξ)` and `(G, ζ)` of `Trans` are equal if the functors are equal and the
components of `ξ` and `ζ` agree under this equality. -/
lemma Hom.ext_of_eq {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (hF : f.F = g.F)
    (hξ : ∀ c, f.ξ.hom.app c = eqToHom (by rw [hF]) ≫ g.ξ.hom.app c ≫ eqToHom (by rw [hF])) :
    f = g := by
  obtain ⟨F, ξ⟩ := f
  obtain ⟨G, ζ⟩ := g
  dsimp at hF
  subst hF
  simp only [eqToHom_refl, id_comp, comp_id] at hξ
  have : ξ = ζ := by ext c; exact hξ c
  subst this
  rfl

/-- The natural transformation underlying the 2-morphism of `Trans` given by an equality of
1-morphisms is the one given by the equality of the underlying functors. -/
@[simp] lemma eqToHom_τ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).τ = eqToHom (congrArg Hom.F h) := by
  subst h; rfl

/-- **Lemma B.2** (`lem:trans_is_2-cat`): `Trans` is a *strict* 2-category: composition of
1-morphisms is associative and unital on the nose, and the associators and unitors are
identities. -/
@[paper GL26 "lem:trans_is_2-cat" "arbitrary endofunctors, strict"]
instance instStrict : Bicategory.Strict TransCat.{v, u} where
  id_comp f := Hom.ext rfl (heq_of_eq (by ext c; simp))
  comp_id f := Hom.ext rfl (heq_of_eq (by ext c; simp))
  assoc f g h := Hom.ext rfl (heq_of_eq (by ext c; simp))
  leftUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  rightUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  associator_eqToIso f g h := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl

/-! ### The forgetful 2-functor `Trans → Cat` -/

/-- The forgetful 2-functor `Trans → Cat`: it forgets the
translation, forgets `ξ`, and is the identity on 2-morphisms.  It is a strict pseudofunctor
(Mathlib's `StrictPseudofunctor`): it preserves identities and composition of 1-morphisms
on the nose, and all 2-cell operations. -/
def forget : StrictPseudofunctor TransCat.{v, u} Cat.{v, u} :=
  StrictPseudofunctor.mk'
    { obj X := X.base
      map f := Cat.Hom.ofFunctor f.F
      map₂ η := Cat.Hom₂.ofNatTrans η.τ
      map₂_id f := rfl
      map₂_comp η θ := rfl
      map_id X := rfl
      map_comp f g := rfl
      map₂_whisker_left f g g' η := by
        ext x; simp only [Cat.Hom₂.comp_app]; exact ((id_comp _).trans (comp_id _)).symm
      map₂_whisker_right η g := by
        ext x; simp only [Cat.Hom₂.comp_app]; exact ((id_comp _).trans (comp_id _)).symm
      map₂_left_unitor f := by ext x; exact (comp_id _).symm
      map₂_right_unitor f := by ext x; exact (comp_id _).symm
      map₂_associator f g h := by
        ext x; exact ((id_comp _).trans (comp_id _)).symm }

/-- The forgetful 2-functor `Trans → Cat` sends a category with translation to its underlying
category. -/
@[simp] lemma forget_obj (X : TransCat.{v, u}) : forget.obj X = X.base := rfl

/-- The forgetful 2-functor `Trans → Cat` sends a 1-morphism `(F, ξ)` to `F`. -/
@[simp] lemma forget_map {X Y : TransCat.{v, u}} (f : X ⟶ Y) :
    forget.map f = Cat.Hom.ofFunctor f.F := rfl

/-- The forgetful 2-functor `Trans → Cat` sends a 2-morphism to its underlying natural
transformation. -/
@[simp] lemma forget_map₂ {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g) :
    forget.map₂ η = Cat.Hom₂.ofNatTrans η.τ := rfl

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor is faithful on
2-morphisms (a transnatural transformation is a natural transformation with a property). -/
@[paper GL26 "lem:trans_is_2-cat" "arbitrary endofunctors, faithful"]
theorem forget_map₂_injective {X Y : TransCat.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g ↦ forget.map₂ η) := by
  intro η θ h
  ext1
  exact congrArg Cat.Hom₂.toNatTrans h

/-! ### Uniqueness -/

section Uniqueness

variable {ι : Type*} {F : ι → TransCat.{v, u}}

variable (F) in
/-- The 2-cell data of the bicategory `Trans.instBicategory`, on the family `F`. -/
def TwoCellData.ofBicategory : TwoCellData F where
  id₂ f := 𝟙 f
  vcomp {_ _ f g h} α β := ((α : f ⟶ g) ≫ (β : g ⟶ h) : f ⟶ h)
  whiskerLeft f _ _ β := f ◁ β
  whiskerRight α h := α ▷ h
  assocHom f g h := (α_ f g h).hom
  assocInv f g h := (α_ f g h).inv
  leftUnitorHom f := (λ_ f).hom
  leftUnitorInv f := (λ_ f).inv
  rightUnitorHom f := (ρ_ f).hom
  rightUnitorInv f := (ρ_ f).inv

variable (F) in
/-- The forgetful assignment sends the 2-cell data of the bicategory `Trans` to those of `Cat`. -/
lemma TwoCellData.isOverCat_ofBicategory : (TwoCellData.ofBicategory F).IsOverCat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;>
    (try refine ⟨?_, ?_⟩) <;> rfl

/-- 2-cell data on a family `F : ι → TransCat` which the forgetful assignment sends to the data
of `Cat` is the data of `Trans.instBicategory`: the forgetful assignment is faithful on
2-morphisms. -/
theorem TwoCellData.eq_ofBicategory (D : TwoCellData F) (hD : D.IsOverCat) :
    D = TwoCellData.ofBicategory F := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  ext1
  · funext X Y f; exact Hom₂.ext (h1 f)
  · funext X Y f g h α β; exact Hom₂.ext (h2 α β)
  · funext X Y Z f g h β; exact Hom₂.ext (h3 f β)
  · funext X Y Z f g α h; exact Hom₂.ext (h4 α h)
  · funext W X Y Z f g h; exact Hom₂.ext ((h5 f g h).1.trans (associator_hom_τ f g h).symm)
  · funext W X Y Z f g h; exact Hom₂.ext ((h5 f g h).2.trans (associator_inv_τ f g h).symm)
  · funext X Y f; exact Hom₂.ext ((h6 f).1.trans (leftUnitor_hom_τ f).symm)
  · funext X Y f; exact Hom₂.ext ((h6 f).2.1.trans (leftUnitor_inv_τ f).symm)
  · funext X Y f; exact Hom₂.ext ((h6 f).2.2.1.trans (rightUnitor_hom_τ f).symm)
  · funext X Y f; exact Hom₂.ext ((h6 f).2.2.2.trans (rightUnitor_inv_τ f).symm)

variable (F) in
/-- The 2-cell data of `Trans.instBicategory` satisfies the axioms of a bicategory. -/
theorem TwoCellData.isBicategory_ofBicategory : (TwoCellData.ofBicategory F).IsBicategory where
  id_vcomp := by intros; apply id_comp
  vcomp_id := by intros; apply comp_id
  vcomp_assoc := by intros; apply assoc
  whiskerLeft_id := by intros; apply Bicategory.whiskerLeft_id
  whiskerLeft_comp := by intros; apply Bicategory.whiskerLeft_comp
  id_whiskerLeft := by intros; apply Bicategory.id_whiskerLeft
  comp_whiskerLeft := by intros; apply Bicategory.comp_whiskerLeft
  id_whiskerRight := by intros; apply Bicategory.id_whiskerRight
  comp_whiskerRight := by intros; apply Bicategory.comp_whiskerRight
  whiskerRight_id := by intros; apply Bicategory.whiskerRight_id
  whiskerRight_comp := by intros; apply Bicategory.whiskerRight_comp
  whisker_assoc := by intros; apply Bicategory.whisker_assoc
  whisker_exchange := by intros; apply Bicategory.whisker_exchange
  pentagon := by intros; apply Bicategory.pentagon
  triangle := by intros; apply Bicategory.triangle
  assocHom_assocInv := by intros; apply Iso.hom_inv_id
  assocInv_assocHom := by intros; apply Iso.inv_hom_id
  leftUnitorHom_leftUnitorInv := by intros; apply Iso.hom_inv_id
  leftUnitorInv_leftUnitorHom := by intros; apply Iso.inv_hom_id
  rightUnitorHom_rightUnitorInv := by intros; apply Iso.hom_inv_id
  rightUnitorInv_rightUnitorHom := by intros; apply Iso.inv_hom_id

/-- 2-cell data on objects of `Trans` which the forgetful assignment sends to the data of `Cat`
satisfies the axioms of a bicategory: by faithfulness on 2-morphisms, it is the data of
`Trans.instBicategory`. -/
theorem TwoCellData.isBicategory_of_isOverCat (D : TwoCellData F) (hD : D.IsOverCat) :
    D.IsBicategory :=
  D.eq_ofBicategory hD ▸ TwoCellData.isBicategory_ofBicategory F

variable (F) in
/-- **Lemma B.2** (`lem:trans_is_2-cat`), for a family `F : ι → TransCat` of categories with an
endofunctor: the 1-cells `(F, ξ)`, their composition and identities, and the transnatural
transformations as 2-cells being given, there is exactly one choice of the remaining data of a
2-category (identity 2-cells, vertical composition, whiskerings, associators, unitors) which
satisfies the axioms of a bicategory and which the forgetful assignment to `Cat` sends to the data
of `Cat`, namely that of `Trans.instBicategory`.  Uniqueness is faithfulness of the forgetful
assignment on 2-morphisms.  For the family of all categories with translation it is
`CatWithTranslation.existsUnique_twoCellData`. -/
@[paper GL26 "lem:trans_is_2-cat" "uniqueness, arbitrary endofunctors"]
theorem TwoCellData.existsUnique_isBicategory_isOverCat :
    ∃! D : TwoCellData F, D.IsBicategory ∧ D.IsOverCat :=
  ⟨TwoCellData.ofBicategory F,
    ⟨TwoCellData.isBicategory_ofBicategory F, TwoCellData.isOverCat_ofBicategory F⟩,
    fun D hD ↦ D.eq_ofBicategory hD.2⟩

end Uniqueness

/-! ### Adjunctions in the 2-category `Trans` -/

variable {X Y : TransCat.{v, u}}

/-- An adjunction in `Trans` over a given one in `Cat` ([GL26, Lemma B.4 (5)]): `(F, ξ) ⊣ (G, ζ)` is
an adjunction in the 2-category `Trans` (Mathlib's `Bicategory.Adjunction` in
`Trans.instBicategory`) whose unit and counit are the unit `η` and counit `ε` of the given
adjunction `adj : F ⊣ G` in `Cat`. -/
def IsAdjunctionInTrans (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) : Prop :=
  ∃ A : Bicategory.Adjunction f g, A.unit.τ = adj.unit ∧ A.counit.τ = adj.counit

/-- **Definition B.3(1)** (`def:transadjunction`): a
**transadjunction** `f ⊣ g` is an adjunction in the 2-category `Trans` (Mathlib's
`Bicategory.Adjunction` in `Trans.instBicategory`).  `IsAdjunctionInTrans` asks moreover that its
unit and counit be those of a given adjunction in `Cat`.  An abbreviation: the definition of the
source is Mathlib's notion in this 2-category.

The source statement is quoted at `CatWithTranslation.Transadjunction`. -/
@[paper GL26 "def:transadjunction" "(1), arbitrary endofunctors"]
abbrev Transadjunction (f : X ⟶ Y) (g : Y ⟶ X) :=
  Bicategory.Adjunction f g

/-- **Definition B.3(2)** (`def:transadjunction`): a
**transequivalence** between `X` and `Y` is an equivalence in the 2-category `Trans` (Mathlib's
`Bicategory.Equivalence` in `Trans.instBicategory`: 1-morphisms both ways with invertible unit and
counit satisfying a triangle identity).  An abbreviation: the definition of the source is Mathlib's
notion in this 2-category.

The source statement is quoted at `CatWithTranslation.Transequivalence`. -/
@[paper GL26 "def:transadjunction" "(2), arbitrary endofunctors"]
abbrev Transequivalence (X Y : TransCat.{v, u}) :=
  Bicategory.Equivalence X Y

/-- The unit and the counit of `adj` are transnatural (`IsTransAdjunction`,
`library/TriangulatedCategories/Defs.lean`) if and only if they are the unit and the counit of an
adjunction in the bicategory `Trans`. -/
theorem isTransAdjunction_iff (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) :
    IsTransAdjunction adj f.ξ g.ξ ↔ IsAdjunctionInTrans f g adj := by
  constructor
  · intro h
    obtain ⟨hu, hc⟩ := isTransAdjunction_iff_and.1 h
    let A : Bicategory.Adjunction f g :=
      { unit := ⟨adj.unit, unitTransnatural_iff.1 hu⟩
        counit := ⟨adj.counit, counitTransnatural_iff.1 hc⟩
        left_triangle := by
          ext c
          simp [leftZigzag, bicategoricalComp]
        right_triangle := by
          ext c
          simp [rightZigzag, bicategoricalComp] }
    exact ⟨A, rfl, rfl⟩
  · rintro ⟨A, hu, hc⟩
    refine isTransAdjunction_iff_and.2
      ⟨unitTransnatural_iff.2 ?_, counitTransnatural_iff.2 ?_⟩
    · have := A.unit.transnat
      rw [hu] at this
      exact this
    · have := A.counit.transnat
      rw [hc] at this
      exact this

section B4

variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be 1-morphisms of categories with translation and `adj : F ⊣ G`
an adjunction in `Cat`, with unit `η` and counit `ε`.  The following are equivalent:
(1) `(ξ, ζ⁻¹)` are mates; (2) `ε` is transnatural; (3) `η` is transnatural; (4) the Hom-set
square commutes; (5) `(F, ξ) ⊣ (G, ζ)` is an adjunction in the 2-category `Trans`
(Mathlib's `Bicategory.Adjunction` in `Trans.instBicategory`) with unit `η` and
counit `ε`.

`C`, `C'` live in the universes of `TransCat.{v, u}`.  The universe-polymorphic form, with (5)
in unit/counit form, is `Trans.areMates_tfae_isTransAdjunction`.

The translations `T`, `T'` are arbitrary endofunctors here; the statement for autoequivalences, with
(5) in the 2-category `CatWithTranslation`, is `CatWithTranslation.areMates_tfae`. -/
@[paper GL26 "lem:equiv_transadj" "arbitrary endofunctors"]
theorem areMates_tfae :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ, IsAdjunctionInTrans (Hom.of F ξ) (Hom.of G ζ) adj] := by
  have h := areMates_tfae_isTransAdjunction adj ξ ζ
  have h5 : IsTransAdjunction adj ξ ζ ↔ IsAdjunctionInTrans (Hom.of F ξ) (Hom.of G ζ) adj :=
    isTransAdjunction_iff (Hom.of F ξ) (Hom.of G ζ) adj
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := (h.out 1 5).trans h5
  tfae_finish

end B4

/-! ### The 2-category of categories whose translation is an autoequivalence -/

namespace CatWithTranslation

/-- **Lemma B.2** (`lem:trans_is_2-cat`): `Trans` is a strict 2-category.

Source statement: Categories with translation along with the data from \Cref{def:cat_with_trans}
assemble uniquely into a $2$-category $\mathbf{Trans}$ such that $\mathbf{Trans}\to \mathbf{Cat}$ is
a $2$-functor. -/
@[paper GL26 "lem:trans_is_2-cat" "(strict)"]
instance instStrict : Bicategory.Strict CatWithTranslation.{v, u} :=
  inferInstanceAs (Bicategory.Strict (InducedBicategory TransCat.{v, u} toTransCat))

/-- The inclusion of the 2-category of categories with an autoequivalence as translation into the
one with arbitrary endofunctors. -/
def toTrans : StrictPseudofunctor CatWithTranslation.{v, u} TransCat.{v, u} :=
  InducedBicategory.forget (F := toTransCat)

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor `Trans → Cat`, which forgets the
translations and the isomorphisms `ξ`. -/
def forget : StrictPseudofunctor CatWithTranslation.{v, u} Cat.{v, u} :=
  toTrans.comp CategoricalPreliminaries.Trans.forget

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor `Trans → Cat` is faithful on
2-morphisms.

Source statement: Categories with translation along with the data from \Cref{def:cat_with_trans}
assemble uniquely into a $2$-category $\mathbf{Trans}$ such that $\mathbf{Trans}\to \mathbf{Cat}$ is
a $2$-functor.

Faithfulness on $2$-morphisms is implicit in the statement: a $2$-morphism of $\mathbf{Trans}$ is a
natural transformation with a property. -/
@[paper GL26 "lem:trans_is_2-cat" "(faithful)"]
theorem forget_map₂_injective {X Y : CatWithTranslation.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g ↦ forget.map₂ η) := by
  intro η θ h
  apply InducedBicategory.hom₂_ext
  exact CategoricalPreliminaries.Trans.forget_map₂_injective _ _ h

/-- **Lemma B.2** (`lem:trans_is_2-cat`): categories with translation, their 1-morphisms with
their composition and identities, and the transnatural transformations being given, there is exactly
one choice of the remaining data of a 2-category (identity 2-cells, vertical composition,
whiskerings, associators, unitors) which satisfies the axioms of a bicategory and which the
forgetful assignment `Trans → Cat` sends to the data of `Cat`: that of `Trans.instBicategory` on the
categories with translation, which is the data of `CatWithTranslation.instBicategory`
(`InducedBicategory`).

Source statement: "Categories with translation along with the data from
Definition B.1 assemble uniquely into a $2$-category $\mathbf{Trans}$ such that
$\mathbf{Trans}\to \mathbf{Cat}$ is a $2$-functor."  The 2-functor is strict
(`CatWithTranslation.forget`): the operations are those of `Cat`. -/
@[paper GL26 "lem:trans_is_2-cat" "(uniqueness)"]
theorem existsUnique_twoCellData :
    ∃! D : TwoCellData toTransCat.{v, u}, D.IsBicategory ∧ D.IsOverCat :=
  TwoCellData.existsUnique_isBicategory_isOverCat toTransCat

variable {X Y : CatWithTranslation.{v, u}}

/-- **Definition B.3(2)** (`def:transadjunction`): a **transequivalence** between `X` and `Y` is
an equivalence in the 2-category `Trans` (Mathlib's `Bicategory.Equivalence` in
`CatWithTranslation.instBicategory`).  An abbreviation: the definition of the source is Mathlib's
notion in this 2-category.

Source statement: A transequivalence is an equivalence in the $2$-category $\mathbf{Trans}$. -/
@[paper GL26 "def:transadjunction" "(2)"]
abbrev Transequivalence (X Y : CatWithTranslation.{v, u}) :=
  Bicategory.Equivalence X Y

/-- An adjunction between the underlying 1-morphisms in the 2-category with arbitrary endofunctors
(`Trans.instBicategory`) is an adjunction in the 2-category of categories with an autoequivalence as
translation. -/
def adjunctionMk {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f.hom g.hom) :
    Transadjunction f g where
  unit := ⟨A.unit⟩
  counit := ⟨A.counit⟩
  left_triangle := InducedBicategory.hom₂_ext A.left_triangle
  right_triangle := InducedBicategory.hom₂_ext A.right_triangle

/-- An adjunction in the 2-category of categories with an autoequivalence as translation is an
adjunction between the underlying 1-morphisms in the 2-category with arbitrary endofunctors
(`Trans.instBicategory`). -/
def adjunctionHom {f : X ⟶ Y} {g : Y ⟶ X} (A : Transadjunction f g) :
    Bicategory.Adjunction f.hom g.hom where
  unit := A.unit.hom
  counit := A.counit.hom
  left_triangle := congrArg InducedBicategory.Hom₂.hom A.left_triangle
  right_triangle := congrArg InducedBicategory.Hom₂.hom A.right_triangle

/-- Being an adjunction with given unit and counit in the 2-category of categories with an
autoequivalence as translation is the same as being one in `Trans.instBicategory`, of which it is a
full sub-2-category. -/
theorem isAdjunctionInTrans_iff (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.hom.F ⊣ g.hom.F) :
    IsAdjunctionInTrans f g adj ↔ CategoricalPreliminaries.Trans.IsAdjunctionInTrans f.hom g.hom
      adj :=
  isAdjunctionInTrans_iff_exists.trans
    ⟨fun ⟨A, hu, hc⟩ ↦ ⟨adjunctionHom A, hu, hc⟩, fun ⟨A, hu, hc⟩ ↦ ⟨adjunctionMk A, hu, hc⟩⟩

section B4

variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  [T.IsEquivalence] [T'.IsEquivalence] {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be functors of categories with translation and `adj : F ⊣ G` an
adjunction in `Cat`, with unit `η` and counit `ε`.  The following are equivalent:
(1) `(ξ, ζ⁻¹)` are mates; (2) `ε` is transnatural; (3) `η` is transnatural; (4) the Hom-set
square commutes; (5) `η` and `ε` are transnatural and `(F, G, η, ε)` is an adjunction in
`Trans`.

`C`, `C'` live in the universes of `CatWithTranslation.{v, u}`.  The form for arbitrary
endofunctors is `Trans.areMates_tfae`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ and
$(G,\zeta)\colon (\mathcal{C}^\prime,T^\prime)\to(\mathcal{C},T)$ be functors of categories with
translation. Suppose $F\dashv G$ in $\mathbf{Cat}$ with unit and counit $\eta$ and $\epsilon$,
respectively. The following are equivalent: (1) $(\xi,\zeta^{-1})$ are mates under the diagram [with
horizontal edges $T$, $T^\prime$ and $F\dashv G$ on both vertical sides] (2) $\epsilon$ is
transnatural. (3) $\eta$ is transnatural. (4) For all objects $c\in\mathcal{C}$ and
$d\in\mathcal{C}^\prime$, the following diagram commutes: [the ladder with rows
$\mathcal{C}^\prime(Fc,d)\cong\mathcal{C}(c,Gd)$, $\mathcal{C}^\prime(T^\prime Fc,T^\prime d)$ and
$\mathcal{C}(Tc,TGd)$, $\mathcal{C}^\prime(FTc,T^\prime d)\cong\mathcal{C}(Tc,GT^\prime d)$ and
vertical maps $T^\prime$, $\xi_c^\ast$ on the left, $T$, $\zeta_{d,\ast}^{-1}$ on the right] (5)
$\eta$ and $\epsilon$ are transnatural and $(F,G,\eta,\epsilon)$ is an adjunction in
$\mathbf{Trans}$. -/
@[paper GL26 "lem:equiv_transadj"]
theorem areMates_tfae :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ, IsAdjunctionInTrans (homOf F ξ) (homOf G ζ) adj] := by
  have h := CategoricalPreliminaries.Trans.areMates_tfae adj ξ ζ
  have h5 := isAdjunctionInTrans_iff (homOf F ξ) (homOf G ζ) adj
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := (h.out 1 5).trans h5.symm
  tfae_finish

/-- **Lemma B.5(1)** (`lem:adj_and_equiv_in_trans`) with adjunctions in the 2-category
`Trans`: there is a unique `ζ` such that `(F, ξ) ⊣ (G, ζ)` is an adjunction in `Trans` with unit
and counit those of `adj`. -/
@[paper GL26 "lem:adj_in_trans" "uniqueness, as an adjunction in Trans"]
theorem existsUnique_isAdjunctionInTrans :
    ∃! ζ : T' ⋙ G ≅ G ⋙ T, IsAdjunctionInTrans (homOf F ξ) (homOf G ζ) adj := by
  obtain ⟨ζ, hζ, huniq⟩ := existsUnique_isTransAdjunction adj ξ
  have key : ∀ ζ' : T' ⋙ G ≅ G ⋙ T, IsTransAdjunction adj ξ ζ' ↔
      IsAdjunctionInTrans (homOf F ξ) (homOf G ζ') adj := fun ζ' ↦
    (isTransAdjunction_iff (Trans.Hom.of F ξ) (Trans.Hom.of G ζ') adj).trans
      (isAdjunctionInTrans_iff (homOf F ξ) (homOf G ζ') adj).symm
  exact ⟨ζ, (key ζ).1 hζ, fun ζ' h ↦ huniq ζ' ((key ζ').2 h)⟩

end B4

/-! ### Adjoints and equivalences in the 2-category `Trans` -/

/-- The adjunction `F ⊣ G` of functors underlying an adjunction `(F, ξ) ⊣ (G, ζ)` in the
2-category `Trans`. -/
def Transadjunction.toCat {f : X ⟶ Y} {g : Y ⟶ X} (A : Transadjunction f g) :
    f.hom.F ⊣ g.hom.F :=
  Adjunction.ofCat (forget.mapAdjunction A)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`) in the 2-category `Trans`: a 1-morphism `(F, ξ)` of
categories with translation has a right adjoint in `Trans` (Mathlib's
`Bicategory.IsLeftAdjoint`) if and only if `F` has a right adjoint in `Cat`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it
has a right adjoint in $\mathbf{Trans}$. -/
@[paper GL26 "lem:adj_in_trans" "(in Trans)"]
theorem isLeftAdjoint_iff (f : X ⟶ Y) :
    f.hom.F.IsLeftAdjoint ↔ Bicategory.IsLeftAdjoint f := by
  constructor
  · intro _
    obtain ⟨ζ, hζ, -⟩ := existsUnique_isAdjunctionInTrans (T := X.toTransCat.T)
      (T' := Y.toTransCat.T) (Adjunction.ofIsLeftAdjoint f.hom.F) f.hom.ξ
    obtain ⟨A, -, -⟩ := isAdjunctionInTrans_iff_exists.1 hζ
    exact .mk A
  · intro _
    exact (Transadjunction.toCat (Bicategory.Adjunction.ofIsLeftAdjoint f)).isLeftAdjoint

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), for left adjoints, in the 2-category `Trans`: a
1-morphism `(G, ζ)` of categories with translation has a left adjoint in `Trans` (Mathlib's
`Bicategory.IsRightAdjoint`) if and only if `G` has a left adjoint in `Cat`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. [...] There is a similar statement for left adjoints. -/
@[paper GL26 "lem:adj_in_trans" "(left adjoints, in Trans)"]
theorem isRightAdjoint_iff (g : Y ⟶ X) :
    g.hom.F.IsRightAdjoint ↔ Bicategory.IsRightAdjoint g := by
  constructor
  · intro _
    obtain ⟨ξ, hξ, -⟩ := existsUnique_isTransAdjunction_left (T := X.toTransCat.T)
      (T' := Y.toTransCat.T) (Adjunction.ofIsRightAdjoint g.hom.F) g.hom.ξ
    obtain ⟨A, -, -⟩ := isAdjunctionInTrans_iff_exists.1
      ((isAdjunctionInTrans_iff (homOf _ ξ) g _).2
        ((isTransAdjunction_iff (Trans.Hom.of _ ξ) g.hom _).1 hξ))
    exact .mk A
  · intro _
    exact (Transadjunction.toCat (Bicategory.Adjunction.ofIsRightAdjoint g)).isRightAdjoint

/-- **Lemma B.5(2)** (`lem:equiv_in_trans`) in the 2-category `Trans`: a 1-morphism `(F, ξ)`
of categories with translation is the 1-morphism of a transequivalence (`Transequivalence`) if
and only if `F` is an equivalence of categories.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. [...] $F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is
an equivalence in $\mathbf{Trans}$. -/
@[paper GL26 "lem:equiv_in_trans" "(in Trans)"]
theorem isEquivalence_iff_exists_transequivalence (f : X ⟶ Y) :
    f.hom.F.IsEquivalence ↔ ∃ e : Transequivalence X Y, e.hom = f := by
  constructor
  · intro _
    let E := f.hom.F.asEquivalence
    obtain ⟨ζ, hζ, -⟩ := existsUnique_isAdjunctionInTrans (T := X.toTransCat.T)
      (T' := Y.toTransCat.T) E.toAdjunction f.hom.ξ
    obtain ⟨A, hu, hc⟩ := isAdjunctionInTrans_iff_exists.1 hζ
    have hu' : IsTransnatural (𝟙 X : X ⟶ X).hom.ξ (f ≫ homOf E.inverse ζ).hom.ξ
        E.unitIso.hom :=
      (congrArg (IsTransnatural _ _) hu).mp A.unit.hom.transnat
    have hc' : IsTransnatural (homOf E.inverse ζ ≫ f).hom.ξ (𝟙 Y : Y ⟶ Y).hom.ξ
        E.counitIso.hom :=
      (congrArg (IsTransnatural _ _) hc).mp A.counit.hom.transnat
    have e₁ : (InducedBicategory.isoMk (isoMk E.unitIso hu')).hom = A.unit :=
      InducedBicategory.hom₂_ext (Hom₂.ext ((isoMk_hom_τ _ hu').trans hu.symm))
    have e₂ : (InducedBicategory.isoMk (isoMk E.counitIso hc')).hom = A.counit :=
      InducedBicategory.hom₂_ext (Hom₂.ext ((isoMk_hom_τ _ hc').trans hc.symm))
    exact ⟨{ hom := f
             inv := homOf E.inverse ζ
             unit := InducedBicategory.isoMk (isoMk E.unitIso hu')
             counit := InducedBicategory.isoMk (isoMk E.counitIso hc')
             left_triangle := Iso.ext ((congrArg₂ leftZigzag e₁ e₂).trans A.left_triangle) },
      rfl⟩
  · rintro ⟨e, rfl⟩
    exact (CategoryTheory.Equivalence.mk e.hom.hom.F e.inv.hom.F
      ⟨e.unit.hom.hom.τ, e.unit.inv.hom.τ,
        congrArg (fun k ↦ k.hom.τ) e.unit.hom_inv_id,
        congrArg (fun k ↦ k.hom.τ) e.unit.inv_hom_id⟩
      ⟨e.counit.hom.hom.τ, e.counit.inv.hom.τ,
        congrArg (fun k ↦ k.hom.τ) e.counit.hom_inv_id,
        congrArg (fun k ↦ k.hom.τ) e.counit.inv_hom_id⟩).isEquivalence_functor

end CatWithTranslation

end Trans

end DCAG.CategoricalPreliminaries
