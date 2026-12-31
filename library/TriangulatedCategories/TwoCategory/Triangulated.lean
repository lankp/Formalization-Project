/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Preliminaries.Categories.Bicategory.InducedBicategory
public import Preliminaries.Categories.Bicategory.StrictPseudofunctor
public import Preliminaries.DerivedCategories.Shift.CommShift
public import TriangulatedCategories.Functor
public import TriangulatedCategories.TwoCategory.Transadjunction
public import TriangulatedCategories.TwoCategory.Translation
import TriangulatedCategories.Basic

/-!
# The 2-category `Triang` of triangulated categories

* **The 2-category** ([GL26, Definition B.8]): triangulated categories, triangulated functors
  `(F, ξ)`, with `ξ : F(X⟦1⟧) ≅ F(X)⟦1⟧`, and trinatural transformations, the natural
  transformations that give a morphism of triangles on every distinguished triangle, form a
  2-category `Triang`.
  - `Triang.TriangCat` is the type of objects; `Triang.instBicategory` the bicategory
    structure, all of whose 2-cell operations (identities, vertical composition, whiskerings,
    associators, unitors) are computed in `Cat`;
  - `Triang.Hom.ofOne` is the 1-morphism of a pair `(F, ξ)`, `ξ` the isomorphism in degree one;
  - `Triang.instStrict`: it is a strict 2-category;
  - `Triang.toCatWithTranslation : StrictPseudofunctor TriangCat Trans.CatWithTranslation`
    exhibits it as a 2-subcategory of `Trans`: it is injective on 1-morphisms
    (`Triang.toCatWithTranslation_map_injective`) and bijective on 2-morphisms
    (`Triang.toCatWithTranslation_map₂_bijective`, since a natural transformation is trinatural if
    and only if it is compatible with the translations); composed with the inclusion
    of `Trans` into the 2-category with arbitrary endofunctors it is `Triang.toTrans`
    (`Triang.toCatWithTranslation_comp_toTrans`, `Triang.toTrans_map₂_bijective`);
  - `Triang.forget : StrictPseudofunctor TriangCat Cat` is the forgetful 2-functor, faithful on
    2-morphisms (`Triang.forget_map₂_injective`).
* **Triadjunctions** ([GL26, Definition B.9]): an adjunction in `Triang` is Mathlib's
  `Bicategory.Adjunction` in `Triang.instBicategory`.  `Triang.isAdjunctionInTriang_iff`
  shows that an adjunction `F ⊣ G` in `Cat` between triangulated functors underlies an
  adjunction in `Triang` with the same unit and counit if and only if its unit and counit
  commute with the shifts (Mathlib's `Adjunction.CommShift`); `Triang.adjunctionOfCommShift`
  and `Triang.Adjunction.toCat` pass between the two.
* **Adjoints and equivalences in `Triang`** ([GL26, Lemma B.10]): a triangulated functor has a right
  (left) adjoint in `Cat` if and only if it has one in `Triang` (`Triang.isLeftAdjoint_iff`,
  `Triang.isRightAdjoint_iff`); the adjoint in `Triang` is `Triang.Hom.rightAdjoint`
  (`Triang.Hom.leftAdjoint`), with the unit and counit of the adjunction in `Cat`
  (`Triang.isAdjunctionInTriang_rightAdjoint`, `Triang.isAdjunctionInTriang_leftAdjoint`), and it is
  the only one (`Triang.eq_rightAdjoint_of_isAdjunctionInTriang`,
  `Triang.eq_leftAdjoint_of_isAdjunctionInTriang`); a triangulated functor is an equivalence of
  categories if and only if it is the 1-morphism of a triequivalence
  (`Triang.isEquivalence_iff_exists_triequivalence`).

## Non-vacuity

`DCAG.Examples.nonempty_triangCat`: the homotopy category `K(Ab)` of complexes of abelian
groups is an object of `Triang` (Mathlib's `HomotopyCategory` is triangulated);
`DCAG.Examples.nonempty_adjunction_triangCat`: every object carries the identity
triadjunction.

## Implementation notes

* A triangulated category is a Mathlib pretriangulated category with shift by `ℤ` satisfying the
  octahedral axiom (`IsTriangulated`); the translation `T` is `shiftFunctor C (1 : ℤ)`.
* A triangulated functor `(F, ξ)` is a functor `F` with Mathlib's `Functor.CommShift F ℤ` (the
  isomorphism `ξ` is `F.commShiftIso 1`; Mathlib asks for the whole compatible family in every
  degree) and `Functor.IsTriangulated F`.
* A trinatural transformation is a natural transformation with Mathlib's `NatTrans.CommShift τ ℤ`.
  By `DCAG.CategoricalPreliminaries.isTrinatural_tfae` this is equivalent to giving a morphism of
  triangles on every distinguished triangle (`DCAG.CategoricalPreliminaries.IsTrinatural`) and to
  compatibility with `ξ` alone (transnaturality; [GL26, Lemma B.7]).

* Objects are bundled at fixed universe levels: `TriangCat.{v, u}` has underlying category in
  `Cat.{v, u}`.

## References

* [GL26, Definitions B.6, B.8 and B.9, Lemmas B.7 and B.10]
-/

@[expose] public section

universe v u

namespace DCAG.CategoricalPreliminaries

namespace Triang

open CategoryTheory Category Functor Bicategory Limits Pretriangulated

/-- A 2-morphism of `Triang`, a natural transformation compatible with the shifts, is trinatural: it
gives a morphism of triangles on every distinguished triangle. -/
theorem Hom₂.isTrinatural {X Y : TriangCat.{v, u}} {f g : Hom X Y} (η : Hom₂ f g) :
    IsTrinatural f.F g.F η.τ.app :=
  isTrinatural_of_commShift η.τ

/-! ### The bicategory -/

/-- Two 2-morphisms of `Triang` are equal if their underlying natural transformations are. -/
@[ext]
lemma hom₂_ext {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} {α β : f ⟶ g} (h : α.τ = β.τ) :
    α = β :=
  Hom₂.ext h

/-- The natural transformation underlying the 2-isomorphism of `Triang` given by a natural
isomorphism `e` that commutes with the shifts is `e`. -/
@[simp] lemma isoMk_hom_τ {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    [NatTrans.CommShift e.hom ℤ] : (isoMk e).hom.τ = e.hom := rfl

/-- The natural transformation underlying the inverse of the 2-isomorphism of `Triang` given by a
natural isomorphism `e` that commutes with the shifts is the inverse of `e`. -/
@[simp] lemma isoMk_inv_τ {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    [NatTrans.CommShift e.hom ℤ] : (isoMk e).inv.τ = e.inv := rfl

/-- The left whiskering in `Triang` is the left whiskering of the underlying natural
transformations. -/
@[simp] lemma whiskerLeft_τ {X Y Z : TriangCat.{v, u}} (f : X ⟶ Y) {g h : Y ⟶ Z}
    (η : g ⟶ h) : (f ◁ η).τ = Functor.whiskerLeft f.F η.τ := rfl

/-- The right whiskering in `Triang` is the right whiskering of the underlying natural
transformations. -/
@[simp] lemma whiskerRight_τ {X Y Z : TriangCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g)
    (h : Y ⟶ Z) : (η ▷ h).τ = Functor.whiskerRight η.τ h.F := rfl

/-- The associator of `Triang` is the associator of the underlying functors. -/
@[simp] lemma associator_hom_τ {W X Y Z : TriangCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).hom.τ = (Functor.associator f.F g.F h.F).hom := rfl

/-- The inverse of the associator of `Triang` is the inverse of the associator of the underlying
functors. -/
@[simp] lemma associator_inv_τ {W X Y Z : TriangCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).inv.τ = (Functor.associator f.F g.F h.F).inv := rfl

/-- The left unitor of `Triang` is the left unitor of the underlying functor. -/
@[simp] lemma leftUnitor_hom_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).hom.τ = (Functor.leftUnitor f.F).hom := rfl

/-- The inverse of the left unitor of `Triang` is the inverse of the left unitor of the underlying
functor. -/
@[simp] lemma leftUnitor_inv_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).inv.τ = (Functor.leftUnitor f.F).inv := rfl

/-- The right unitor of `Triang` is the right unitor of the underlying functor. -/
@[simp] lemma rightUnitor_hom_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).hom.τ = (Functor.rightUnitor f.F).hom := rfl

/-- The inverse of the right unitor of `Triang` is the inverse of the right unitor of the underlying
functor. -/
@[simp] lemma rightUnitor_inv_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).inv.τ = (Functor.rightUnitor f.F).inv := rfl

/-! ### Strictness -/

/-- **The 1-morphism of `Triang` given by a pair `(F, ξ)`** ([GL26, Definition B.8]):
a functor `F` with a natural isomorphism `ξ : F(X⟦1⟧) ≅ F(X)⟦1⟧` such that the image
`(F f, F g, ξ ∘ F h)` of every distinguished triangle `(f, g, h)` is distinguished.  Its translation
isomorphism in degree one is `ξ` (`Hom.ofOne_commShiftIso_one`). -/
@[simps F]
noncomputable def Hom.ofOne {X Y : TriangCat.{v, u}} (F : X.base ⥤ Y.base)
    (ξ : shiftFunctor X.base (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor Y.base (1 : ℤ))
    (h : ∀ T ∈ distTriang X.base, Triangle.mk (F.map T.mor₁) (F.map T.mor₂)
      (F.map T.mor₃ ≫ ξ.hom.app T.obj₁) ∈ distTriang Y.base) : X ⟶ Y :=
  letI := Functor.CommShift.ofOne ξ
  haveI := (F.isTriangulated_ofOne_iff ξ).2 h
  ⟨F⟩

/-- The 1-morphism of `Triang` given by a pair `(F, ξ)` has the translation isomorphism `ξ` in
degree one. -/
@[simp]
lemma Hom.ofOne_commShiftIso_one {X Y : TriangCat.{v, u}} (F : X.base ⥤ Y.base)
    (ξ : shiftFunctor X.base (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor Y.base (1 : ℤ))
    (h : ∀ T ∈ distTriang X.base, Triangle.mk (F.map T.mor₁) (F.map T.mor₂)
      (F.map T.mor₃ ≫ ξ.hom.app T.obj₁) ∈ distTriang Y.base) :
    (Hom.ofOne F ξ h).commShift.commShiftIso 1 = ξ :=
  Functor.CommShift.ofOne_commShiftIso_one ξ

/-- Two 1-morphisms of `Triang` with the same functor are equal when their translation
isomorphisms agree in every degree. -/
lemma Hom.ext_of_commShiftIso {X Y : TriangCat.{v, u}} (F : X.base ⥤ Y.base)
    (i₁ i₂ : F.CommShift ℤ) (t₁ : @Functor.IsTriangulated _ _ _ _ _ _ F i₁ _ _ _ _ _ _ _ _)
    (t₂ : @Functor.IsTriangulated _ _ _ _ _ _ F i₂ _ _ _ _ _ _ _ _)
    (h : ∀ n : ℤ, @Functor.commShiftIso _ _ _ _ F ℤ _ _ _ i₁ n =
      @Functor.commShiftIso _ _ _ _ F ℤ _ _ _ i₂ n) :
    (@Hom.mk X Y F i₁ t₁) = @Hom.mk X Y F i₂ t₂ := by
  have : i₁ = i₂ := Functor.CommShift.ext h
  subst this
  rfl

/-- The natural transformation underlying the 2-morphism of `Triang` given by an equality of
1-morphisms is the one given by the equality of the underlying functors. -/
@[simp] lemma eqToHom_τ {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).τ = eqToHom (congrArg Hom.F h) := by
  subst h; rfl

/-- **Definition B.8** (`def:triang`): `Triang` is a strict 2-category: composition of
triangulated functors is associative and unital on the nose (the translation isomorphisms of the
two sides agree in every degree), and the associators and unitors are identities.

Source statement: The category of triangulated categories $\mathbf{Triang}$ has as objects the
triangulated categories, as $1$-morphisms the triangulated functors and as $2$-morphisms the
trinatural transformations. By \Cref{lem:trans_is_2-cat,lem:transnat_is_trinat}, it follows that
$\mathbf{Triang}$ is a $2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(strict)"]
instance instStrict : Bicategory.Strict TriangCat.{v, u} where
  id_comp f := Hom.ext_of_commShiftIso _ _ _ _ _ fun n ↦ by
    ext c
    change ((𝟭 _ ⋙ f.F).commShiftIso n).hom.app c = (f.F.commShiftIso n).hom.app c
    simp [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
  comp_id f := Hom.ext_of_commShiftIso _ _ _ _ _ fun n ↦ by
    ext c
    change ((f.F ⋙ 𝟭 _).commShiftIso n).hom.app c = (f.F.commShiftIso n).hom.app c
    simp [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
  assoc f g h := Hom.ext_of_commShiftIso _ _ _ _ _ fun n ↦ by
    ext c
    refine (Functor.commShiftIso_comp_hom_app (f.F ⋙ g.F) h.F n c).trans ?_
    refine Eq.trans ?_ (Functor.commShiftIso_comp_hom_app f.F (g.F ⋙ h.F) n c).symm
    simp [Functor.commShiftIso_comp_hom_app]
  leftUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  rightUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  associator_eqToIso f g h := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl

/-! ### The forgetful 2-functor `Triang → Cat` -/

/-- The forgetful 2-functor `Triang → Cat`: it forgets the shift data and is the identity on
2-morphisms.  It is a strict pseudofunctor (Mathlib's `StrictPseudofunctor`). -/
def forget : StrictPseudofunctor TriangCat.{v, u} Cat.{v, u} :=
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

/-- **Definition B.8** (`def:triang`): the forgetful 2-functor `Triang → Cat` is faithful on
2-morphisms. -/
theorem forget_map₂_injective {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g ↦ forget.map₂ η) := by
  intro η θ h
  ext1
  exact congrArg Cat.Hom₂.toNatTrans h

/-! ### `Triang` as a 2-subcategory of `Trans` -/

/-- **Definition B.8** (`def:triang`), with values in the 2-category `Trans.TransCat` of
categories with an arbitrary endofunctor: the strict 2-functor sending a triangulated category to
its underlying category with the endofunctor `shiftFunctor _ 1`, a triangulated functor `F` to
`(F, F.commShiftIso 1)`, and a trinatural transformation to itself, which is transnatural
(`isTrinatural_tfae`).  It is the composite of `toCatWithTranslation` and the inclusion of
`Trans` (`toCatWithTranslation_comp_toTrans`).

Source statement: The category of triangulated categories $\mathbf{Triang}$ has as objects the
triangulated categories, as $1$-morphisms the triangulated functors and as $2$-morphisms the
trinatural transformations. By \Cref{lem:trans_is_2-cat,lem:transnat_is_trinat}, it follows that
$\mathbf{Triang}$ is a $2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(2-subcategory of Trans, arbitrary endofunctors)"]
def toTrans : StrictPseudofunctor TriangCat.{v, u} Trans.TransCat.{v, u} :=
  StrictPseudofunctor.mk'
    { obj X := ⟨X.base, shiftFunctor X.base (1 : ℤ)⟩
      map f := (⟨f.F, f.F.commShiftIso (1 : ℤ)⟩ : Trans.Hom _ _)
      map₂ η := ⟨η.τ, by exact Trans.isTransnatural_iff.2 fun c ↦
        (NatTrans.shift_app_comm η.τ (1 : ℤ) c).symm⟩
      map₂_id f := rfl
      map₂_comp η θ := rfl
      map_id X := Trans.Hom.ext rfl (heq_of_eq (by ext c; simp [Functor.commShiftIso_id_hom_app]))
      map_comp f g := Trans.Hom.ext rfl (heq_of_eq (by
        ext c; exact (Functor.commShiftIso_comp_hom_app f.F g.F (1 : ℤ) c).trans (by simp)))
      map₂_whisker_left f g g' η := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right η g := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor f := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact (Category.comp_id _).symm
      map₂_right_unitor f := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact (Category.comp_id _).symm
      map₂_associator f g h := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm }

/-- The 2-functor `Triang → Trans` is faithful on 2-morphisms. -/
theorem toTrans_map₂_injective {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g ↦ toTrans.map₂ η) := by
  intro η θ h
  apply Hom₂.ext
  exact congrArg Trans.Hom₂.τ h

/-- **Definition B.8** (`def:triang`), the 2-morphisms: the 2-morphisms of `Triang` between two
triangulated functors are exactly the 2-morphisms between their images in the 2-category
`Trans.TransCat` of categories with an arbitrary endofunctor, that is, the transnatural
transformations (`isTrinatural_tfae`).

Source statement: The category of triangulated categories $\mathbf{Triang}$ has as objects the
triangulated categories, as $1$-morphisms the triangulated functors and as $2$-morphisms the
trinatural transformations. By \Cref{lem:trans_is_2-cat,lem:transnat_is_trinat}, it follows that
$\mathbf{Triang}$ is a $2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(2-subcategory of Trans, 2-morphisms, arbitrary endofunctors)"]
theorem toTrans_map₂_bijective {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Bijective (fun η : f ⟶ g ↦ toTrans.map₂ η) := by
  refine ⟨toTrans_map₂_injective f g, fun θ ↦ ?_⟩
  have h : NatTrans.CommShift (F₁ := f.F) (F₂ := g.F) θ.τ ℤ :=
    ((isTrinatural_tfae (F := f.F) (G := g.F) θ.τ).out 2 3).1 θ.transnat
  exact ⟨⟨θ.τ⟩, rfl⟩

/-- **Definition B.8** (`def:triang`): `Triang` is a 2-subcategory of `Trans`.  The strict
2-functor from `Triang` to the 2-category `Trans` of categories with translation
(`Trans.CatWithTranslation`) sends a triangulated category to its underlying
category with the translation `shiftFunctor _ 1`, an autoequivalence, a triangulated functor
`F` to `(F, F.commShiftIso 1)`, and a trinatural transformation to itself, which is transnatural
(`isTrinatural_tfae`).  It is injective on 1-morphisms
(`toCatWithTranslation_map_injective`) and bijective on 2-morphisms
(`toCatWithTranslation_map₂_bijective`).

Source statement: By Lemma B.2 and Lemma B.7, it follows that $\mathbf{Triang}$ is a
$2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(2-subcategory of Trans)"]
def toCatWithTranslation :
    StrictPseudofunctor TriangCat.{v, u} Trans.CatWithTranslation.{v, u} :=
  StrictPseudofunctor.mk''
    { obj X := { toTransCat := ⟨X.base, shiftFunctor X.base (1 : ℤ)⟩ }
      map f := InducedBicategory.mkHom (⟨f.F, f.F.commShiftIso (1 : ℤ)⟩ : Trans.Hom _ _)
      map₂ η := InducedBicategory.mkHom₂
        ⟨η.τ, by exact Trans.isTransnatural_iff.2 fun c ↦
          (NatTrans.shift_app_comm η.τ (1 : ℤ) c).symm⟩
      map₂_id f := rfl
      map₂_comp η θ := rfl
      map_id X := by exact InducedBicategory.hom_ext (toTrans.map_id X)
      map_comp f g := by exact InducedBicategory.hom_ext (toTrans.map_comp f g)
      map₂_whisker_left f g g' η := by
        apply InducedBicategory.hom₂_ext
        refine Eq.trans ?_ (InducedBicategory.eqToHom_comp_comp_eqToHom_hom (C := Trans.TransCat)
          (F := Trans.CatWithTranslation.toTransCat) _ _ _).symm
        apply Trans.Hom₂.ext
        ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right η g := by
        apply InducedBicategory.hom₂_ext
        refine Eq.trans ?_ (InducedBicategory.eqToHom_comp_comp_eqToHom_hom (C := Trans.TransCat)
          (F := Trans.CatWithTranslation.toTransCat) _ _ _).symm
        apply Trans.Hom₂.ext
        ext x
        simp only [Trans.comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm }

/-- The category with translation given by a triangulated category is the one given by `toTrans`. -/
@[simp] lemma toCatWithTranslation_obj_toTransCat (X : TriangCat.{v, u}) :
    (toCatWithTranslation.obj X).toTransCat = toTrans.obj X := rfl

/-- The 1-morphism of categories with translation given by a triangulated functor is the one given
by `toTrans`. -/
@[simp] lemma toCatWithTranslation_map_hom {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (toCatWithTranslation.map f).hom = toTrans.map f := rfl

/-- The 2-morphism of categories with translation given by a 2-morphism of `Triang` is the one given
by `toTrans`. -/
@[simp] lemma toCatWithTranslation_map₂_hom {X Y : TriangCat.{v, u}} {f g : X ⟶ Y}
    (η : f ⟶ g) : (toCatWithTranslation.map₂ η).hom = toTrans.map₂ η := rfl

/-- The 2-functor from `Triang` to the 2-category of categories with an arbitrary endofunctor
is the composite of the 2-functor to `Trans` and the inclusion of `Trans`. -/
theorem toCatWithTranslation_comp_toTrans :
    toCatWithTranslation.{v, u}.comp Trans.CatWithTranslation.toTrans = toTrans :=
  StrictPseudofunctor.ext_of_toPrelaxFunctor rfl

/-- **Definition B.8** (`def:triang`): the 2-functor `Triang → Trans` is injective on 1-morphisms: a
triangulated functor `(F, ξ)` is determined by the functor `F` and the isomorphism
`ξ : T ⋙ F ≅ F ⋙ T'` (that is, `ξ : FT ≅ T'F`), since a commutation with the shifts by `ℤ` is
determined by its isomorphism in degree 1 (`Functor.CommShift.ext_of_one`).

Source statement: By Lemma B.2 and Lemma B.7, it follows that $\mathbf{Triang}$ is a
$2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(2-subcategory of Trans, 1-morphisms)"]
theorem toCatWithTranslation_map_injective (X Y : TriangCat.{v, u}) :
    Function.Injective (fun f : X ⟶ Y ↦ toCatWithTranslation.map f) := by
  rintro @⟨F, i₁, t₁⟩ @⟨G, i₂, t₂⟩ h
  have h' := congrArg InducedBicategory.Hom.hom
    (h : toCatWithTranslation.map _ = toCatWithTranslation.map _)
  obtain rfl : F = G := congrArg Trans.Hom.F h'
  obtain rfl : i₁ = i₂ := Functor.CommShift.ext_of_one (eq_of_heq (Trans.Hom.ext_iff.1 h').2)
  rfl

/-- **Definition B.8** (`def:triang`), the 2-morphisms: the 2-morphisms of `Triang` between two
triangulated functors are exactly the 2-morphisms of `Trans` between their images, that is, the
transnatural transformations (`isTrinatural_tfae`).

Source statement: By Lemma B.2 and Lemma B.7, it follows that $\mathbf{Triang}$ is a
$2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(2-subcategory of Trans, 2-morphisms)"]
theorem toCatWithTranslation_map₂_bijective {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Bijective (fun η : f ⟶ g ↦ toCatWithTranslation.map₂ η) := by
  refine ⟨fun η θ h ↦ ?_, fun θ ↦ ?_⟩
  · have h' := congrArg InducedBicategory.Hom₂.hom h
    exact (toTrans_map₂_bijective f g).1 h'
  obtain ⟨η, hη⟩ := (toTrans_map₂_bijective f g).2 θ.hom
  exact ⟨η, InducedBicategory.hom₂_ext hη⟩

/-! ### Triadjunctions: adjunctions in the 2-category `Triang` -/

variable {X Y : TriangCat.{v, u}}

/-- An adjunction `F ⊣ G` in `Cat` between triangulated functors whose unit and counit commute
with the shifts (Mathlib's `Adjunction.CommShift`) is an adjunction in `Triang`, a *triadjunction*
([GL26, Definition B.9]), with the same unit and counit. -/
def adjunctionOfCommShift (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) [adj.CommShift ℤ] :
    Bicategory.Adjunction f g where
  unit := ⟨adj.unit⟩
  counit := ⟨adj.counit⟩
  left_triangle := by
    ext c
    simp [leftZigzag, bicategoricalComp]
  right_triangle := by
    ext c
    simp [rightZigzag, bicategoricalComp]

/-- The unit of the adjunction in `Triang` given by an adjunction of functors that commutes with the
shifts is the unit of that adjunction. -/
@[simp] lemma adjunctionOfCommShift_unit_τ (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    [adj.CommShift ℤ] : (adjunctionOfCommShift f g adj).unit.τ = adj.unit := rfl

/-- The counit of the adjunction in `Triang` given by an adjunction of functors that commutes with
the shifts is the counit of that adjunction. -/
@[simp] lemma adjunctionOfCommShift_counit_τ (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    [adj.CommShift ℤ] : (adjunctionOfCommShift f g adj).counit.τ = adj.counit := rfl

/-- The adjunction in `Cat` underlying an adjunction in `Triang`. -/
def Adjunction.toCat {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f g) : f.F ⊣ g.F :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit := A.unit.τ
      counit := A.counit.τ
      left_triangle := by
        have h := congrArg Hom₂.τ A.left_triangle
        ext c
        have hc := congrArg (fun τ ↦ τ.app c) h
        simpa [leftZigzag, bicategoricalComp] using hc
      right_triangle := by
        have h := congrArg Hom₂.τ A.right_triangle
        ext c
        have hc := congrArg (fun τ ↦ τ.app c) h
        simpa [rightZigzag, bicategoricalComp] using hc }

/-- The unit of the adjunction of functors underlying an adjunction in `Triang` is the natural
transformation underlying its unit. -/
@[simp] lemma Adjunction.toCat_unit {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f g) :
    (Adjunction.toCat A).unit = A.unit.τ := rfl

/-- The counit of the adjunction of functors underlying an adjunction in `Triang` is the natural
transformation underlying its counit. -/
@[simp] lemma Adjunction.toCat_counit {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) : (Adjunction.toCat A).counit = A.counit.τ := rfl

instance Adjunction.instCommShiftToCat {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f g) :
    (Adjunction.toCat A).CommShift ℤ :=
  CategoryTheory.Adjunction.CommShift.mk' _ ℤ (inferInstanceAs (NatTrans.CommShift A.unit.τ ℤ))

/-- **Definition B.9** (`def:triadjunction`): an adjunction in `Cat` between triangulated functors
underlies an
adjunction in `Triang` if and only if its unit and counit commute with the shifts (Mathlib's
`Adjunction.CommShift`), that is, are trinatural. -/
@[paper GL26 "def:triadjunction" "triadjunctions with given unit and counit in Cat"]
theorem isAdjunctionInTriang_iff (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) :
    IsAdjunctionInTriang f g adj ↔ adj.CommShift ℤ := by
  constructor
  · intro h
    obtain ⟨A, hu, -⟩ := isAdjunctionInTriang_iff_exists.1 h
    have := A.unit.commShift
    rw [hu] at this
    exact CategoryTheory.Adjunction.CommShift.mk' _ ℤ this
  · intro
    exact isAdjunctionInTriang_iff_exists.2 ⟨adjunctionOfCommShift f g adj, rfl, rfl⟩

/-! ### Adjoints and equivalences in the 2-category `Triang` -/

/-- The right adjoint of a triangulated functor as a 1-morphism of `Triang`: for a 1-morphism
`f` of `Triang` and an adjunction `adj : f.F ⊣ G` in `Cat`, the functor `G` with the commutation
with the shifts `adj.rightAdjointCommShift ℤ`, for which it is triangulated. -/
noncomputable def Hom.rightAdjoint (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) : Y ⟶ X :=
  letI := adj.rightAdjointCommShift ℤ
  haveI := (isTriangulated_rightAdjoint_and_isTrinatural adj).1
  ⟨G⟩

/-- The functor underlying the right adjoint 1-morphism of `Triang` given by an adjunction `f.F ⊣ G`
is `G`. -/
@[simp] lemma Hom.rightAdjoint_F (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) :
    (f.rightAdjoint adj).F = G := rfl

/-- The right adjoint 1-morphism of `Triang` given by an adjunction `f.F ⊣ G` commutes with the
shifts by the isomorphisms that the adjunction induces on `G` (Mathlib's
`Adjunction.rightAdjointCommShift`). -/
lemma Hom.rightAdjoint_commShift (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) :
    (f.rightAdjoint adj).commShift = adj.rightAdjointCommShift ℤ := rfl

/-- The left adjoint of a triangulated functor as a 1-morphism of `Triang`: for a 1-morphism
`g` of `Triang` and an adjunction `adj : F ⊣ g.F` in `Cat`, the functor `F` with the commutation
with the shifts `adj.leftAdjointCommShift ℤ`, for which it is triangulated. -/
noncomputable def Hom.leftAdjoint (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) : X ⟶ Y :=
  letI := adj.leftAdjointCommShift ℤ
  haveI := (isTriangulated_leftAdjoint_and_isTrinatural adj).1
  ⟨F⟩

/-- The functor underlying the left adjoint 1-morphism of `Triang` given by an adjunction `F ⊣ g.F`
is `F`. -/
@[simp] lemma Hom.leftAdjoint_F (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) :
    (g.leftAdjoint adj).F = F := rfl

/-- The left adjoint 1-morphism of `Triang` given by an adjunction `F ⊣ g.F` commutes with the
shifts by the isomorphisms that the adjunction induces on `F` (Mathlib's
`Adjunction.leftAdjointCommShift`). -/
lemma Hom.leftAdjoint_commShift (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) :
    (g.leftAdjoint adj).commShift = adj.leftAdjointCommShift ℤ := rfl

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), the conclusion in `Triang`: for a
triangulated functor `(F, ξ)` and a right adjoint `G` of `F` in `Cat` with unit `η` and counit
`ε`, the triangulated functor `(G, ζ)` (`Hom.rightAdjoint`) is right adjoint to `(F, ξ)` in
`Triang`, with unit `η` and counit `ε`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...]
Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$ are trinatural.
Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$.
-/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(in Triang)"]
theorem isAdjunctionInTriang_rightAdjoint (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) :
    IsAdjunctionInTriang f (f.rightAdjoint adj) adj :=
  (isAdjunctionInTriang_iff f (f.rightAdjoint adj) adj).2 (adj.commShift_of_leftAdjoint ℤ)

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness in `Triang`: a right adjoint
of `(F, ξ)` in `Triang` whose adjunction has the unit and counit of an adjunction `adj` in `Cat`
is the 1-morphism `Hom.rightAdjoint` constructed from `adj`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...]
Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint in $\mathbf{Triang}$
in a unique way. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(in Triang, uniqueness)"]
theorem eq_rightAdjoint_of_isAdjunctionInTriang (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    (h : IsAdjunctionInTriang f g adj) : g = f.rightAdjoint adj := by
  have := (isAdjunctionInTriang_iff f g adj).1 h
  exact Hom.ext rfl (heq_of_eq (commShift_eq_rightAdjointCommShift_of_isTrinatural_unit adj
    (isTrinatural_of_commShift adj.unit)))

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`): a triangulated functor has a right
adjoint in `Cat` if and only if it has a right adjoint in `Triang` (Mathlib's
`Bicategory.IsLeftAdjoint` in the 2-category `Triang`).

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. $F$ has
a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint in $\mathbf{Triang}$.

A pair $(F,\xi)$ is the 1-morphism `Hom.ofOne F ξ`. -/
@[paper GL26 "lem:triadjoint_iff_adjoint"]
theorem isLeftAdjoint_iff (f : X ⟶ Y) : f.F.IsLeftAdjoint ↔ Bicategory.IsLeftAdjoint f := by
  constructor
  · intro _
    obtain ⟨A, -, -⟩ :=
      isAdjunctionInTriang_iff_exists.1 (isAdjunctionInTriang_rightAdjoint f (.ofIsLeftAdjoint f.F))
    exact .mk A
  · intro _
    exact (Adjunction.toCat (Bicategory.Adjunction.ofIsLeftAdjoint f)).isLeftAdjoint

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), for left adjoints, the conclusion in
`Triang`: for a triangulated functor `(G, ζ)` and a left adjoint `F` of `G` in `Cat` with unit
`η` and counit `ε`, the triangulated functor `(F, ξ)` (`Hom.leftAdjoint`) is left adjoint to
`(G, ζ)` in `Triang`, with unit `η` and counit `ε`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...] There is
a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, in Triang)"]
theorem isAdjunctionInTriang_leftAdjoint (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) :
    IsAdjunctionInTriang (g.leftAdjoint adj) g adj :=
  (isAdjunctionInTriang_iff (g.leftAdjoint adj) g adj).2 (adj.commShift_of_rightAdjoint ℤ)

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), for left adjoints, uniqueness in
`Triang`: a left adjoint of `(G, ζ)` in `Triang` whose adjunction has the unit and counit of an
adjunction `adj` in `Cat` is the 1-morphism `Hom.leftAdjoint` constructed from `adj`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...] There is
a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, in Triang, uniqueness)"]
theorem eq_leftAdjoint_of_isAdjunctionInTriang (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    (h : IsAdjunctionInTriang f g adj) : f = g.leftAdjoint adj := by
  have := (isAdjunctionInTriang_iff f g adj).1 h
  exact Hom.ext rfl (heq_of_eq (commShift_eq_leftAdjointCommShift_of_isTrinatural_counit adj
    (isTrinatural_of_commShift adj.counit)))

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), for left adjoints: a triangulated functor
has a left adjoint in `Cat` if and only if it has a left adjoint in `Triang` (Mathlib's
`Bicategory.IsRightAdjoint` in the 2-category `Triang`).

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...] There is
a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints)"]
theorem isRightAdjoint_iff (g : Y ⟶ X) : g.F.IsRightAdjoint ↔ Bicategory.IsRightAdjoint g := by
  constructor
  · intro _
    obtain ⟨A, -, -⟩ :=
      isAdjunctionInTriang_iff_exists.1 (isAdjunctionInTriang_leftAdjoint g (.ofIsRightAdjoint g.F))
    exact .mk A
  · intro _
    exact (Adjunction.toCat (Bicategory.Adjunction.ofIsRightAdjoint g)).isRightAdjoint

/-- **Lemma B.10(2)** (`lem:triequiv_iff_equiv`) in the 2-category `Triang`: a triangulated
functor is an equivalence of categories if and only if it is the 1-morphism of a triequivalence,
that is, an equivalence in `Triang`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...] $F$ is
an equivalence in $\mathbf{Cat}$ if, and only if, it is an equivalence in $\mathbf{Triang}$. -/
@[paper GL26 "lem:triequiv_iff_equiv" "(in Triang)"]
theorem isEquivalence_iff_exists_triequivalence (f : X ⟶ Y) :
    f.F.IsEquivalence ↔ ∃ e : Triequivalence X Y, e.hom = f := by
  constructor
  · intro _
    let adj₀ : f.F ⊣ f.F.inv := f.F.asEquivalence.toAdjunction
    let g : Y ⟶ X := f.rightAdjoint adj₀
    let adj : f.F ⊣ g.F := adj₀
    have : adj.CommShift ℤ :=
      (isAdjunctionInTriang_iff f g adj).1 (isAdjunctionInTriang_rightAdjoint f adj₀)
    let u : (𝟙 X : X ⟶ X).F ≅ (f ≫ g).F := f.F.asEquivalence.unitIso
    let c : (g ≫ f).F ≅ (𝟙 Y : Y ⟶ Y).F := f.F.asEquivalence.counitIso
    have hu : NatTrans.CommShift u.hom ℤ := inferInstanceAs (NatTrans.CommShift adj.unit ℤ)
    have hc : NatTrans.CommShift c.hom ℤ := inferInstanceAs (NatTrans.CommShift adj.counit ℤ)
    exact ⟨{ hom := f
             inv := g
             unit := isoMk u
             counit := isoMk c
             left_triangle := Iso.ext (adjunctionOfCommShift f g adj).left_triangle }, rfl⟩
  · rintro ⟨e, rfl⟩
    exact (CategoryTheory.Equivalence.mk e.hom.F e.inv.F
      ⟨e.unit.hom.τ, e.unit.inv.τ, congrArg Hom₂.τ e.unit.hom_inv_id,
        congrArg Hom₂.τ e.unit.inv_hom_id⟩
      ⟨e.counit.hom.τ, e.counit.inv.τ, congrArg Hom₂.τ e.counit.hom_inv_id,
        congrArg Hom₂.τ e.counit.inv_hom_id⟩).isEquivalence_functor

end Triang

end DCAG.CategoricalPreliminaries
