/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.TwoCategory.Transadjunction
import FourierMukai.CategoricalPreliminaries.TwoCategory.Translation
import FourierMukai.ForMathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import FourierMukai.ForMathlib.CategoryTheory.Bicategory.InducedBicategory
import FourierMukai.ForMathlib.CategoryTheory.Shift.CommShift
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The 2-category `Triang` of triangulated categories

This file formalizes, from

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
  (GL26), Appendix B:

* **Definition B.8** (`def:triang`): triangulated categories, triangulated functors and
  trinatural transformations form a 2-category `Triang`.
  - `Triang.TriangCat` is the type of objects; `Triang.instBicategory` the bicategory
    structure, all of whose 2-cell operations (identities, vertical composition, whiskerings,
    associators, unitors) are computed in `Cat`;
  - `Triang.instStrict`: it is a strict 2-category;
  - `Triang.toCatWithTranslation : StrictPseudofunctor TriangCat Trans.CatWithTranslation`
    exhibits it as a 2-subcategory of `Trans`: it is injective on 1-morphisms
    (`Triang.toCatWithTranslation_map_injective`) and bijective on 2-morphisms
    (`Triang.toCatWithTranslation_map₂_bijective`, by Lemma B.7); composed with the inclusion
    of `Trans` into the 2-category with arbitrary endofunctors it is `Triang.toTrans`
    (`Triang.toCatWithTranslation_comp_toTrans`, `Triang.toTrans_map₂_bijective`);
  - `Triang.forget : StrictPseudofunctor TriangCat Cat` is the forgetful 2-functor, faithful on
    2-morphisms (`Triang.forget_faithful`).
* **Definition B.9** (triadjunctions): an adjunction in `Triang` is Mathlib's
  `Bicategory.Adjunction` in `Triang.instBicategory`.  `Triang.isAdjunctionInTriang_iff`
  shows that an adjunction `F ⊣ G` in `Cat` between triangulated functors underlies an
  adjunction in `Triang` with the same unit and counit if and only if its unit and counit
  commute with the shifts (Mathlib's `Adjunction.CommShift`); `Triang.adjunctionOfCommShift`
  and `Triang.Adjunction.toCat` pass between the two.
* **Lemma B.10** in the 2-category `Triang`: a triangulated functor has a right (left) adjoint
  in `Cat` if and only if it has one in `Triang` (`Triang.isLeftAdjoint_iff`,
  `Triang.isRightAdjoint_iff`); the adjoint in `Triang` is `Triang.Hom.rightAdjoint`
  (`Triang.Hom.leftAdjoint`), with the unit and counit of the adjunction in `Cat`
  (`Triang.isAdjunctionInTriang_rightAdjoint`, `Triang.isAdjunctionInTriang_leftAdjoint`), and
  it is the only one (`Triang.eq_rightAdjoint_of_isAdjunctionInTriang`,
  `Triang.eq_leftAdjoint_of_isAdjunctionInTriang`); a triangulated functor is an equivalence of
  categories if and only if it is the 1-morphism of a triequivalence
  (`Triang.isEquivalence_iff_exists_triequivalence`).

Nothing is assumed: no Stacks field, no hypothesis beyond the paper's.

## Non-vacuity

`Triang.nonempty_triangCat`: the homotopy category `K(Ab)` of complexes of abelian groups is an
object of `Triang` (Mathlib's `HomotopyCategory` is triangulated); `Triang.nonempty_adjunction`:
every object carries the identity triadjunction.

## Implementation notes

* A triangulated category is a Mathlib pretriangulated category with shift by `ℤ` satisfying
  the octahedral axiom (`IsTriangulated`); the paper's translation `T` is
  `shiftFunctor C (1 : ℤ)`.
* A triangulated functor `(F, ξ)` is a functor `F` with Mathlib's `Functor.CommShift F ℤ`
  (the paper's `ξ` is `F.commShiftIso 1`; Mathlib asks for the whole compatible family in
  every degree) and `Functor.IsTriangulated F`.  This is the rendering of Definition B.8
  already used in `FourierMukai/CategoricalPreliminaries/TwoCategory/Transadjunction.lean`
  (COVERAGE: Def B.8).
* A trinatural transformation (Definition B.6, `def:trinat_trans`) is a natural
  transformation with Mathlib's `NatTrans.CommShift τ ℤ`.  By Lemma B.7
  (`RelativeFM.isTrinatural_tfae`) this is equivalent to the paper's trinaturality
  (`RelativeFM.IsTrinatural`) and to transnaturality for `ξ`.

* Objects are bundled at fixed universe levels: `TriangCat.{v, u}` has underlying category in
  `Cat.{v, u}`.
-/

@[expose] public section

universe v u

namespace RelativeFM

namespace Triang

open CategoryTheory Category Functor Bicategory Limits Pretriangulated

set_option linter.checkUnivs false in
/-- An object of the 2-category `Triang` (GL26, Definition B.8, `def:triang`): a triangulated
category, i.e. a pretriangulated category with shift by `ℤ` satisfying the octahedral axiom. -/
structure TriangCat where
  /-- The underlying category. -/
  base : Cat.{v, u}
  [preadditive : Preadditive base]
  [hasZeroObject : HasZeroObject base]
  [hasShift : HasShift base ℤ]
  [shift_additive : ∀ n : ℤ, (shiftFunctor base n).Additive]
  [pretriangulated : Pretriangulated base]
  [isTriangulated : IsTriangulated base]

attribute [instance] TriangCat.preadditive TriangCat.hasZeroObject TriangCat.hasShift
  TriangCat.shift_additive TriangCat.pretriangulated TriangCat.isTriangulated

/-- A 1-morphism of `Triang` (GL26, Definition B.8): a triangulated functor, i.e. a functor
with a compatibility with the shifts (Mathlib's `Functor.CommShift`, the paper's `ξ` in
degree 1) sending distinguished triangles to distinguished triangles. -/
@[ext]
structure Hom (X Y : TriangCat.{v, u}) : Type (max u v) where
  /-- The underlying functor. -/
  F : X.base ⥤ Y.base
  [commShift : F.CommShift ℤ]
  [isTriangulated : F.IsTriangulated]

attribute [instance] Hom.commShift Hom.isTriangulated

/-- A 2-morphism of `Triang` (GL26, Definition B.8): a trinatural transformation
(Definition B.6, `def:trinat_trans`), rendered as a natural transformation compatible with
the shifts (Mathlib's `NatTrans.CommShift`; equivalent to trinaturality by Lemma B.7,
`RelativeFM.isTrinatural_tfae`). -/
@[ext]
structure Hom₂ {X Y : TriangCat.{v, u}} (f g : Hom X Y) : Type (max u v) where
  /-- The underlying natural transformation. -/
  τ : f.F ⟶ g.F
  [commShift : NatTrans.CommShift τ ℤ]

attribute [instance] Hom₂.commShift

/-- The trinaturality of a 2-morphism of `Triang` (Definition B.6), from Lemma B.7. -/
theorem Hom₂.isTrinatural {X Y : TriangCat.{v, u}} {f g : Hom X Y} (η : Hom₂ f g) :
    IsTrinatural f.F g.F η.τ.app :=
  isTrinatural_of_commShift η.τ

/-! ### The bicategory -/

/-- The identity 1-morphism (the identity functor). -/
abbrev Hom.id (X : TriangCat.{v, u}) : Hom X X := ⟨𝟭 _⟩

/-- The composite of triangulated functors. -/
abbrev Hom.comp {X Y Z : TriangCat.{v, u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.F ⋙ g.F⟩

instance : CategoryStruct.{max u v} TriangCat.{v, u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

@[simp] lemma id_F (X : TriangCat.{v, u}) : (𝟙 X : X ⟶ X).F = 𝟭 _ := rfl
@[simp] lemma comp_F {X Y Z : TriangCat.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).F = f.F ⋙ g.F := rfl

/-- 2-morphisms compose vertically as in `Cat`. -/
instance homCategory (X Y : TriangCat.{v, u}) : Category.{max u v} (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 f.F⟩
  comp α β := ⟨α.τ ≫ β.τ⟩

@[ext]
lemma hom₂_ext {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} {α β : f ⟶ g} (h : α.τ = β.τ) :
    α = β :=
  Hom₂.ext h

@[simp] lemma id_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) : (𝟙 f : f ⟶ f).τ = 𝟙 f.F := rfl
@[simp] lemma comp_τ {X Y : TriangCat.{v, u}} {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).τ = α.τ ≫ β.τ := rfl

instance {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (α : f ⟶ g) : NatTrans.CommShift α.τ ℤ :=
  Hom₂.commShift α

/-- Build an isomorphism of 1-morphisms of `Triang` from a natural isomorphism whose `hom`
commutes with the shifts (its `inv` then does too, `NatTrans.CommShift.of_iso_inv`). -/
def isoMk {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    [NatTrans.CommShift e.hom ℤ] : f ≅ g where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩

@[simp] lemma isoMk_hom_τ {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    [NatTrans.CommShift e.hom ℤ] : (isoMk e).hom.τ = e.hom := rfl
@[simp] lemma isoMk_inv_τ {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    [NatTrans.CommShift e.hom ℤ] : (isoMk e).inv.τ = e.inv := rfl

/-- **Definition B.8** (`def:triang`): the 2-category `Triang`.  1-cells are triangulated
functors and 2-cells trinatural transformations; all 2-cell operations (identities, vertical
composition, whiskerings, associators, unitors) are computed in `Cat`, and they preserve
compatibility with the shifts (Mathlib's `NatTrans.CommShift` instances).

Source statement: The category of triangulated categories $\mathbf{Triang}$ has as objects the
triangulated categories, as $1$-morphisms the triangulated functors and as $2$-morphisms the
trinatural transformations. By \Cref{lem:trans_is_2-cat,lem:transnat_is_trinat}, it follows that
$\mathbf{Triang}$ is a $2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$.

A trinatural transformation is given as a natural transformation compatible with the shifts, which
is the same by Lemma B.7 (`isTrinatural_tfae`). -/
@[paper GL26 "def:triang"]
instance instBicategory : Bicategory.{max u v, max u v} TriangCat.{v, u} where
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨Functor.whiskerLeft f.F η.τ⟩
  whiskerRight η h := ⟨Functor.whiskerRight η.τ h.F⟩
  associator f g h := isoMk (Functor.associator f.F g.F h.F)
  leftUnitor f := isoMk (Functor.leftUnitor f.F)
  rightUnitor f := isoMk (Functor.rightUnitor f.F)
  whiskerLeft_id := by intros; apply Hom₂.ext; ext; simp
  whiskerLeft_comp := by intros; apply Hom₂.ext; ext; simp
  id_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  comp_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  id_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  comp_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  whiskerRight_id := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whiskerRight_comp := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_assoc := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_exchange := by intros; apply Hom₂.ext; ext; simp
  pentagon := by intros; apply Hom₂.ext; ext; simp [isoMk]
  triangle := by intros; apply Hom₂.ext; ext; simp [isoMk]

@[simp] lemma whiskerLeft_τ {X Y Z : TriangCat.{v, u}} (f : X ⟶ Y) {g h : Y ⟶ Z}
    (η : g ⟶ h) : (f ◁ η).τ = Functor.whiskerLeft f.F η.τ := rfl
@[simp] lemma whiskerRight_τ {X Y Z : TriangCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g)
    (h : Y ⟶ Z) : (η ▷ h).τ = Functor.whiskerRight η.τ h.F := rfl
@[simp] lemma associator_hom_τ {W X Y Z : TriangCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).hom.τ = (Functor.associator f.F g.F h.F).hom := rfl
@[simp] lemma associator_inv_τ {W X Y Z : TriangCat.{v, u}} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (α_ f g h).inv.τ = (Functor.associator f.F g.F h.F).inv := rfl
@[simp] lemma leftUnitor_hom_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).hom.τ = (Functor.leftUnitor f.F).hom := rfl
@[simp] lemma leftUnitor_inv_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (λ_ f).inv.τ = (Functor.leftUnitor f.F).inv := rfl
@[simp] lemma rightUnitor_hom_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).hom.τ = (Functor.rightUnitor f.F).hom := rfl
@[simp] lemma rightUnitor_inv_τ {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (ρ_ f).inv.τ = (Functor.rightUnitor f.F).inv := rfl

/-! ### Strictness -/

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
  id_comp f := Hom.ext_of_commShiftIso _ _ _ _ _ fun n => by
    ext c
    change ((𝟭 _ ⋙ f.F).commShiftIso n).hom.app c = (f.F.commShiftIso n).hom.app c
    simp [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
  comp_id f := Hom.ext_of_commShiftIso _ _ _ _ _ fun n => by
    ext c
    change ((f.F ⋙ 𝟭 _).commShiftIso n).hom.app c = (f.F.commShiftIso n).hom.app c
    simp [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
  assoc f g h := Hom.ext_of_commShiftIso _ _ _ _ _ fun n => by
    ext c
    refine (Functor.commShiftIso_comp_hom_app (f.F ⋙ g.F) h.F n c).trans ?_
    refine Eq.trans ?_ (Functor.commShiftIso_comp_hom_app f.F (g.F ⋙ h.F) n c).symm
    simp [Functor.commShiftIso_comp_hom_app]
  leftUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  rightUnitor_eqToIso f := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl
  associator_eqToIso f g h := by ext : 2; rw [eqToIso.hom, eqToHom_τ]; rfl

/-! ### The forgetful 2-functor `Triang → Cat` -/

/-- The forgetful 2-functor `Triang → Cat` (GL26, Definition B.8: `Triang` is a 2-subcategory
of `Cat` through `Trans`): it forgets the shift data and is the identity on 2-morphisms.  It is
a strict pseudofunctor (Mathlib's `StrictPseudofunctor`). -/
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
theorem forget_faithful {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g => forget.map₂ η) := by
  intro η θ h
  ext1
  exact congrArg Cat.Hom₂.toNatTrans h

/-! ### `Triang` as a 2-subcategory of `Trans` -/

/-- **Definition B.8** (`def:triang`), with values in the 2-category `Trans.TransCat` of
categories with an arbitrary endofunctor: the strict 2-functor sending a triangulated category to
its underlying category with the endofunctor `shiftFunctor _ 1`, a triangulated functor `F` to
`(F, F.commShiftIso 1)`, and a trinatural transformation to itself, transnatural by Lemma B.7
(`lem:transnat_is_trinat`).  It is the composite of `toCatWithTranslation` and the inclusion of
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
      map₂ η := ⟨η.τ, fun c => (NatTrans.shift_app_comm η.τ (1 : ℤ) c).symm⟩
      map₂_id f := rfl
      map₂_comp η θ := rfl
      map_id X := Trans.Hom.ext rfl (heq_of_eq (by
        ext c; simp [Functor.commShiftIso_id_hom_app]))
      map_comp f g := Trans.Hom.ext rfl (heq_of_eq (by
        ext c
        exact (Functor.commShiftIso_comp_hom_app f.F g.F (1 : ℤ) c).trans (by simp)))
      map₂_whisker_left f g g' η := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right η g := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor f := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact (Category.comp_id _).symm
      map₂_right_unitor f := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact (Category.comp_id _).symm
      map₂_associator f g h := by
        apply Trans.Hom₂.ext; ext x
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm }

/-- The 2-functor `Triang → Trans` is faithful on 2-morphisms. -/
theorem toTrans_map₂_injective {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Injective (fun η : f ⟶ g => toTrans.map₂ η) := by
  intro η θ h
  apply Hom₂.ext
  exact congrArg Trans.Hom₂.τ h

/-- **Definition B.8** (`def:triang`), "by Lemma B.7": the 2-morphisms of `Triang` between two
triangulated functors are exactly the 2-morphisms between their images in the 2-category
`Trans.TransCat` of categories with an arbitrary endofunctor, that is, the transnatural
transformations (Lemma B.7, `isTrinatural_tfae`).

Source statement: The category of triangulated categories $\mathbf{Triang}$ has as objects the
triangulated categories, as $1$-morphisms the triangulated functors and as $2$-morphisms the
trinatural transformations. By \Cref{lem:trans_is_2-cat,lem:transnat_is_trinat}, it follows that
$\mathbf{Triang}$ is a $2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$. -/
@[paper GL26 "def:triang" "(2-subcategory of Trans, 2-morphisms, arbitrary endofunctors)"]
theorem toTrans_map₂_bijective {X Y : TriangCat.{v, u}} (f g : X ⟶ Y) :
    Function.Bijective (fun η : f ⟶ g => toTrans.map₂ η) := by
  refine ⟨toTrans_map₂_injective f g, fun θ => ?_⟩
  have h : NatTrans.CommShift (F₁ := f.F) (F₂ := g.F) θ.τ ℤ :=
    ((isTrinatural_tfae (F := f.F) (G := g.F) θ.τ).out 2 3).1 θ.transnat
  exact ⟨⟨θ.τ⟩, rfl⟩

/-- **Definition B.8** (`def:triang`): `Triang` is a 2-subcategory of `Trans`.  The strict
2-functor from `Triang` to the 2-category `Trans` of categories with translation
(`Trans.CatWithTranslation`, Definition B.1) sends a triangulated category to its underlying
category with the translation `shiftFunctor _ 1`, an autoequivalence, a triangulated functor
`F` to `(F, F.commShiftIso 1)`, and a trinatural transformation to itself, transnatural by
Lemma B.7 (`lem:transnat_is_trinat`).  It is injective on 1-morphisms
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
        ⟨η.τ, fun c ↦ (NatTrans.shift_app_comm η.τ (1 : ℤ) c).symm⟩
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
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right η g := by
        apply InducedBicategory.hom₂_ext
        refine Eq.trans ?_ (InducedBicategory.eqToHom_comp_comp_eqToHom_hom (C := Trans.TransCat)
          (F := Trans.CatWithTranslation.toTransCat) _ _ _).symm
        apply Trans.Hom₂.ext
        ext x
        simp only [Trans.homCategory_comp_τ, Trans.eqToHom_τ]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm }

@[simp] lemma toCatWithTranslation_obj_toTransCat (X : TriangCat.{v, u}) :
    (toCatWithTranslation.obj X).toTransCat = toTrans.obj X := rfl
@[simp] lemma toCatWithTranslation_map_hom {X Y : TriangCat.{v, u}} (f : X ⟶ Y) :
    (toCatWithTranslation.map f).hom = toTrans.map f := rfl
@[simp] lemma toCatWithTranslation_map₂_hom {X Y : TriangCat.{v, u}} {f g : X ⟶ Y}
    (η : f ⟶ g) : (toCatWithTranslation.map₂ η).hom = toTrans.map₂ η := rfl

/-- The 2-functor from `Triang` to the 2-category of categories with an arbitrary endofunctor
is the composite of the 2-functor to `Trans` and the inclusion of `Trans`. -/
theorem toCatWithTranslation_comp_toTrans :
    toCatWithTranslation.{v, u}.comp Trans.CatWithTranslation.toTrans = toTrans :=
  StrictPseudofunctor.ext_of_toPrelaxFunctor rfl

/-- **Definition B.8** (`def:triang`): the 2-functor `Triang → Trans` is injective on
1-morphisms: a triangulated functor `(F, ξ)` is determined by the functor `F` and the
isomorphism `ξ : T ⋙ F ≅ F ⋙ T'` (the paper's `ξ : FT ≅ T'F`), since a commutation with the
shifts by `ℤ` is determined by its isomorphism in degree 1
(`Functor.CommShift.ext_of_one`).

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

/-- **Definition B.8** (`def:triang`), "by Lemma B.7": the 2-morphisms of `Triang` between two
triangulated functors are exactly the 2-morphisms of `Trans` between their images, that is, the
transnatural transformations (Lemma B.7, `isTrinatural_tfae`).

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

/-! ### Triadjunctions (Definition B.9) -/

variable {X Y : TriangCat.{v, u}}

/-- An adjunction `F ⊣ G` in `Cat` between triangulated functors whose unit and counit commute
with the shifts (Mathlib's `Adjunction.CommShift`) is an adjunction in `Triang` (a
triadjunction, Definition B.9) with the same unit and counit. -/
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

@[simp] lemma adjunctionOfCommShift_unit_τ (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    [adj.CommShift ℤ] : (adjunctionOfCommShift f g adj).unit.τ = adj.unit := rfl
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
        have hc := congrArg (fun τ => τ.app c) h
        simpa [leftZigzag, bicategoricalComp] using hc
      right_triangle := by
        have h := congrArg Hom₂.τ A.right_triangle
        ext c
        have hc := congrArg (fun τ => τ.app c) h
        simpa [rightZigzag, bicategoricalComp] using hc }

@[simp] lemma Adjunction.toCat_unit {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f g) :
    (Adjunction.toCat A).unit = A.unit.τ := rfl
@[simp] lemma Adjunction.toCat_counit {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) : (Adjunction.toCat A).counit = A.counit.τ := rfl

instance Adjunction.toCat_commShift {f : X ⟶ Y} {g : Y ⟶ X} (A : Bicategory.Adjunction f g) :
    (Adjunction.toCat A).CommShift ℤ :=
  CategoryTheory.Adjunction.CommShift.mk' _ ℤ (inferInstanceAs (NatTrans.CommShift A.unit.τ ℤ))

/-- **Definition B.9(1)** (`def:triadjunction`): a **triadjunction** `f ⊣ g` is an adjunction in
the 2-category `Triang` (Mathlib's `Bicategory.Adjunction` in `Triang.instBicategory`); `f` is
left triadjoint to `g` and `g` right triadjoint to `f`.

Source statement: A triadjunction is an adjunction $F\dashv G$ in the $2$-category
$\mathbf{Triang}$. We say $F$ is left triadjoint to $G$ and that $G$ is right triadjoint to $F$. -/
@[paper GL26 "def:triadjunction" "(1)"]
abbrev Triadjunction (f : X ⟶ Y) (g : Y ⟶ X) :=
  Bicategory.Adjunction f g

/-- **Definition B.9(2)** (`def:triadjunction`): a **triequivalence** (triangulated equivalence)
between `X` and `Y` is an equivalence in the 2-category `Triang` (Mathlib's
`Bicategory.Equivalence` in `Triang.instBicategory`).

Source statement: A triequivalence (or triangulated equivalence) is an equivalence in the
$2$-category $\mathbf{Triang}$. -/
@[paper GL26 "def:triadjunction" "(2)"]
abbrev Triequivalence (X Y : TriangCat.{v, u}) :=
  Bicategory.Equivalence X Y

/-- An adjunction `adj : F ⊣ G` in `Cat` between triangulated functors **underlies an
adjunction in `Triang`** (Definition B.9) if some `Bicategory.Adjunction f g` in `Triang` has
unit and counit those of `adj`. -/
def IsAdjunctionInTriang (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) : Prop :=
  ∃ A : Bicategory.Adjunction f g, A.unit.τ = adj.unit ∧ A.counit.τ = adj.counit

/-- **Definition B.9** (`def:triadjunction`): an adjunction in `Cat` between triangulated functors
underlies an
adjunction in `Triang` if and only if its unit and counit commute with the shifts (Mathlib's
`Adjunction.CommShift`; trinatural by Lemma B.7). -/
@[paper GL26 "def:triadjunction" "triadjunctions with given unit and counit in Cat"]
theorem isAdjunctionInTriang_iff (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) :
    IsAdjunctionInTriang f g adj ↔ adj.CommShift ℤ := by
  constructor
  · rintro ⟨A, hu, -⟩
    have := A.unit.commShift
    rw [hu] at this
    exact CategoryTheory.Adjunction.CommShift.mk' _ ℤ this
  · intro
    exact ⟨adjunctionOfCommShift f g adj, rfl, rfl⟩

/-! ### Adjoints and equivalences in `Triang` (Lemma B.10) -/

/-- The right adjoint of a triangulated functor as a 1-morphism of `Triang`: for a 1-morphism
`f` of `Triang` and an adjunction `adj : f.F ⊣ G` in `Cat`, the functor `G` with the commutation
with the shifts `adj.rightAdjointCommShift ℤ`, for which it is triangulated
(Lemma B.10(1)). -/
noncomputable def Hom.rightAdjoint (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) : Y ⟶ X :=
  letI := adj.rightAdjointCommShift ℤ
  haveI := (isTriangulated_rightAdjoint_and_isTrinatural adj).1
  ⟨G⟩

@[simp] lemma Hom.rightAdjoint_F (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) :
    (f.rightAdjoint adj).F = G := rfl

lemma Hom.rightAdjoint_commShift (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) :
    (f.rightAdjoint adj).commShift = adj.rightAdjointCommShift ℤ := rfl

/-- The left adjoint of a triangulated functor as a 1-morphism of `Triang`: for a 1-morphism
`g` of `Triang` and an adjunction `adj : F ⊣ g.F` in `Cat`, the functor `F` with the commutation
with the shifts `adj.leftAdjointCommShift ℤ`, for which it is triangulated (Lemma B.10(1), for
left adjoints). -/
noncomputable def Hom.leftAdjoint (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) : X ⟶ Y :=
  letI := adj.leftAdjointCommShift ℤ
  haveI := (isTriangulated_leftAdjoint_and_isTrinatural adj).1
  ⟨F⟩

@[simp] lemma Hom.leftAdjoint_F (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) :
    (g.leftAdjoint adj).F = F := rfl

lemma Hom.leftAdjoint_commShift (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) :
    (g.leftAdjoint adj).commShift = adj.leftAdjointCommShift ℤ := rfl

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), the conclusion in `Triang`: for a
triangulated functor `(F, ξ)` and a right adjoint `G` of `F` in `Cat` with unit `η` and counit
`ε`, the triangulated functor `(G, ζ)` (`Hom.rightAdjoint`) is right adjoint to `(F, ξ)` in
`Triang`, with unit `η` and counit `ε`.

Source statement: Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural.  Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit
$\eta$ and $\epsilon$. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(in Triang)"]
theorem isAdjunctionInTriang_rightAdjoint (f : X ⟶ Y) {G : Y.base ⥤ X.base} (adj : f.F ⊣ G) :
    IsAdjunctionInTriang f (f.rightAdjoint adj) adj :=
  (isAdjunctionInTriang_iff f (f.rightAdjoint adj) adj).2 (adj.commShift_of_leftAdjoint ℤ)

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness in `Triang`: a right adjoint
of `(F, ξ)` in `Triang` whose adjunction has the unit and counit of an adjunction `adj` in `Cat`
is the 1-morphism `Hom.rightAdjoint` constructed from `adj`.

Source statement: Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right
adjoint in $\mathbf{Triang}$ in a unique way. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(in Triang, uniqueness)"]
theorem eq_rightAdjoint_of_isAdjunctionInTriang (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    (h : IsAdjunctionInTriang f g adj) : g = f.rightAdjoint adj := by
  have := (isAdjunctionInTriang_iff f g adj).1 h
  exact Hom.ext rfl (heq_of_eq (commShift_eq_rightAdjointCommShift_of_isTrinatural_unit adj
    (isTrinatural_of_commShift adj.unit)))

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`): a triangulated functor has a right
adjoint in `Cat` if and only if it has a right adjoint in `Triang` (Mathlib's
`Bicategory.IsLeftAdjoint` in the 2-category `Triang`).

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right
adjoint in $\mathbf{Triang}$. -/
@[paper GL26 "lem:triadjoint_iff_adjoint"]
theorem isLeftAdjoint_iff (f : X ⟶ Y) : f.F.IsLeftAdjoint ↔ Bicategory.IsLeftAdjoint f := by
  constructor
  · intro _
    obtain ⟨A, -, -⟩ := isAdjunctionInTriang_rightAdjoint f (.ofIsLeftAdjoint f.F)
    exact .mk A
  · intro _
    exact (Adjunction.toCat (Bicategory.Adjunction.ofIsLeftAdjoint f)).isLeftAdjoint

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), for left adjoints, the conclusion in
`Triang`: for a triangulated functor `(G, ζ)` and a left adjoint `F` of `G` in `Cat` with unit
`η` and counit `ε`, the triangulated functor `(F, ξ)` (`Hom.leftAdjoint`) is left adjoint to
`(G, ζ)` in `Triang`, with unit `η` and counit `ε`.

Source statement: There is a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, in Triang)"]
theorem isAdjunctionInTriang_leftAdjoint (g : Y ⟶ X) {F : X.base ⥤ Y.base} (adj : F ⊣ g.F) :
    IsAdjunctionInTriang (g.leftAdjoint adj) g adj :=
  (isAdjunctionInTriang_iff (g.leftAdjoint adj) g adj).2 (adj.commShift_of_rightAdjoint ℤ)

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), for left adjoints, uniqueness in
`Triang`: a left adjoint of `(G, ζ)` in `Triang` whose adjunction has the unit and counit of an
adjunction `adj` in `Cat` is the 1-morphism `Hom.leftAdjoint` constructed from `adj`.

Source statement: There is a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, in Triang, uniqueness)"]
theorem eq_leftAdjoint_of_isAdjunctionInTriang (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F)
    (h : IsAdjunctionInTriang f g adj) : f = g.leftAdjoint adj := by
  have := (isAdjunctionInTriang_iff f g adj).1 h
  exact Hom.ext rfl (heq_of_eq (commShift_eq_leftAdjointCommShift_of_isTrinatural_counit adj
    (isTrinatural_of_commShift adj.counit)))

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), for left adjoints: a triangulated functor
has a left adjoint in `Cat` if and only if it has a left adjoint in `Triang` (Mathlib's
`Bicategory.IsRightAdjoint` in the 2-category `Triang`).

Source statement: There is a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints)"]
theorem isRightAdjoint_iff (g : Y ⟶ X) : g.F.IsRightAdjoint ↔ Bicategory.IsRightAdjoint g := by
  constructor
  · intro _
    obtain ⟨A, -, -⟩ := isAdjunctionInTriang_leftAdjoint g (.ofIsRightAdjoint g.F)
    exact .mk A
  · intro _
    exact (Adjunction.toCat (Bicategory.Adjunction.ofIsRightAdjoint g)).isRightAdjoint

/-- **Lemma B.10(2)** (`lem:triequiv_iff_equiv`) in the 2-category `Triang`: a triangulated
functor is an equivalence of categories if and only if it is the 1-morphism of a triequivalence
(Definition B.9(2)).

Source statement: $F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is an
equivalence in $\mathbf{Triang}$. -/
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

/-- The triangulated category `C` as an object of `Triang`. -/
abbrev TriangCat.of (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] : TriangCat.{v, u} :=
  @TriangCat.mk (Cat.of C) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

/-! ### Non-vacuity -/

/-- Non-vacuity of Definition B.8: the homotopy category of cochain complexes of abelian groups
is a triangulated category, an object of `Triang`. -/
theorem nonempty_triangCat : Nonempty TriangCat.{0, 1} :=
  ⟨TriangCat.of (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ))⟩

/-- Non-vacuity of Definition B.9: the identity 1-morphism of an object of `Triang` is left
adjoint to itself in `Triang`. -/
theorem nonempty_adjunction (X : TriangCat.{v, u}) :
    Nonempty (Bicategory.Adjunction (𝟙 X) (𝟙 X)) :=
  ⟨Bicategory.Adjunction.id X⟩

end Triang

end RelativeFM
