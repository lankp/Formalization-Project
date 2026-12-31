/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Defs

/-!
# Characterizing lemmas for functors, mates and transnatural transformations

Lemmas on the definitions of `library/TriangulatedCategories/Defs.lean`: the conditions that a
functor restricts to an equivalence, or to a fully faithful functor, between two properties of
objects; essentially dense functors; the ladder of Hom-sets of two adjunctions; equivalences in a
bicategory; the conditions on transnatural and trinatural transformations and on adjunctions of
categories with translation and of triangulated categories; and the localizing closure.
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory

universe w

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- `F` restricts to an equivalence `P → Q` if and only if it maps `P` into `Q` and the induced
functor `P ⥤ Q` is an equivalence. -/
theorem isEquivalenceOn_iff_exists {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    IsEquivalenceOn P Q F ↔ ∃ h : ∀ X, P X → Q (F.obj X),
      (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).IsEquivalence :=
  .rfl

/-- If `F` restricts to an equivalence `P → Q`, then it maps `P` into `Q`. -/
theorem IsEquivalenceOn.prop_obj {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (h : IsEquivalenceOn P Q F) : ∀ X, P X → Q (F.obj X) :=
  (isEquivalenceOn_iff_exists.1 h).choose

/-- `F` restricts to a fully faithful functor `P → Q` if and only if it maps `P` into `Q` and the
induced functor `P ⥤ Q` is fully faithful. -/
theorem fullyFaithfulOn_iff_exists {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    FullyFaithfulOn P Q F ↔ ∃ h : ∀ X, P X → Q (F.obj X),
      (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).Full ∧
        (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).Faithful :=
  Iff.rfl

/-- For the value `false` of the parameter, `FFOrEquivOn` says that `F` restricts to a fully
faithful functor from `P` to `Q`. -/
@[simp] theorem fFOrEquivOn_false (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    FFOrEquivOn false P Q F = FullyFaithfulOn P Q F := rfl

/-- For the value `true` of the parameter, `FFOrEquivOn` says that `F` restricts to an equivalence
from `P` to `Q`. -/
@[simp] theorem fFOrEquivOn_true (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    FFOrEquivOn true P Q F = IsEquivalenceOn P Q F := rfl

/-- `L` is essentially dense if and only if every object lies in `⟨L(X)⟩₁` for some `X`. -/
theorem isEssentiallyDense_iff [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {L : C ⥤ D} :
    IsEssentiallyDense L ↔
      ∀ Y, ∃ X, (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 Y :=
  Iff.rfl

/-- The ladder of Hom-sets of `α` and `β` commutes if and only if `β_d ∘ H(f♭)` is adjoint to
`K(f) ∘ α_c` for all `f : F(c) ⟶ d`, where `f♭` is adjoint to `f`. -/
theorem homLadder_iff {E B : Type*} [Category* E] [Category* B] {F : C ⥤ D} {G : D ⥤ C}
    {F' : E ⥤ B} {G' : B ⥤ E} {H : C ⥤ E} {K : D ⥤ B} {adj : F ⊣ G} {adj' : F' ⊣ G'}
    {α : H ⋙ F' ⟶ F ⋙ K} {β : G ⋙ H ⟶ K ⋙ G'} :
    HomLadder adj adj' α β ↔ ∀ (c : C) (d : D) (f : F.obj c ⟶ d),
      adj'.homEquiv (H.obj c) (K.obj d) (α.app c ≫ K.map f) =
        H.map (adj.homEquiv c d f) ≫ β.app d :=
  Iff.rfl

namespace Bicategorical

open Bicategory

universe v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}

/-- `f` is an equivalence if and only if it has a quasi-inverse. -/
theorem isEquivalence_iff :
    IsEquivalence f ↔ ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  Iff.rfl

/-- `f` is representably fully faithful if and only if postcomposition with `f` is fully faithful
on every category of 1-morphisms. -/
theorem representablyFullyFaithful_iff :
    RepresentablyFullyFaithful f ↔ ∀ d : B, (postcomp d f).Full ∧ (postcomp d f).Faithful :=
  Iff.rfl

variable {c d e k : B} {g : c ⟶ e} {h : d ⟶ k} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ k} {r₂ : k ⟶ e}
  {adj₁ : l₁ ⊣ r₁} {adj₂ : l₂ ⊣ r₂} {α : g ≫ l₂ ⟶ l₁ ≫ h} {β : r₁ ≫ g ⟶ h ≫ r₂}

/-- The counit square in a bicategory: the composites of `β` with the counit of `l₂ ⊣ r₂` and of `α`
with the counit of `l₁ ⊣ r₁` are equal. -/
theorem counitSquare_iff :
    CounitSquare adj₁ adj₂ α β ↔
      β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h :=
  Iff.rfl

/-- The unit square in a bicategory: the composites of `α` with the unit of `l₂ ⊣ r₂` and of `β`
with the unit of `l₁ ⊣ r₁` are equal. -/
theorem unitSquare_iff :
    UnitSquare adj₁ adj₂ α β ↔
      𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
        𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) :=
  Iff.rfl

/-- The comparison `(gε) ∘ (η'g)` of two right adjoints of `f` as a composite. -/
theorem unitsComparison_eq {g g' : b ⟶ a} (adj : f ⊣ g) (adj' : f ⊣ g') :
    unitsComparison adj adj' =
      (ρ_ g).inv ≫ g ◁ adj'.unit ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom :=
  rfl

end Bicategorical

namespace Trans

variable {T : C ⥤ C} {T' : D ⥤ D}

/-- `α` is transnatural if and only if `ζ_c ∘ α_{T(c)} = T'(α_c) ∘ ξ_c` for every object `c`. -/
theorem isTransnatural_iff {F G : C ⥤ D} {ξ : T ⋙ F ≅ F ⋙ T'} {ζ : T ⋙ G ≅ G ⋙ T'}
    {α : F ⟶ G} :
    IsTransnatural ξ ζ α ↔
      ∀ c, α.app (T.obj c) ≫ ζ.hom.app c = ξ.hom.app c ≫ T'.map (α.app c) :=
  Iff.rfl

variable {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G} {ξ : T ⋙ F ≅ F ⋙ T'} {ζ : T' ⋙ G ≅ G ⋙ T}

/-- `CounitTransnatural adj ξ ζ` says that the counit of `adj` is a transnatural transformation from
`(F, ξ)(G, ζ)` to the identity. -/
theorem counitTransnatural_iff :
    CounitTransnatural adj ξ ζ ↔ IsTransnatural (compIso ζ ξ) (idIso T') adj.counit :=
  Iff.rfl

/-- `UnitTransnatural adj ξ ζ` says that the unit of `adj` is a transnatural transformation from the
identity to `(G, ζ)(F, ξ)`. -/
theorem unitTransnatural_iff :
    UnitTransnatural adj ξ ζ ↔ IsTransnatural (idIso T) (compIso ξ ζ) adj.unit :=
  Iff.rfl

/-- `(F, ξ) ⊣ (G, ζ)` is a transadjunction if and only if the unit and the counit are
transnatural. -/
theorem isTransAdjunction_iff_and :
    IsTransAdjunction adj ξ ζ ↔ UnitTransnatural adj ξ ζ ∧ CounitTransnatural adj ξ ζ :=
  Iff.rfl

/-- `ξ` and `ζ` are mates if and only if the mate of `ξ` is `ζ⁻¹`. -/
theorem areMates_iff : AreMates adj ξ ζ ↔ mate adj adj ξ.hom = ζ.inv :=
  Iff.rfl

/-- The square of Hom-sets commutes if and only if `ζ⁻¹_d ∘ T(f♭)` is adjoint to `T'(f) ∘ ξ_c` for
all `f : F(c) ⟶ d`, where `f♭` is adjoint to `f`. -/
theorem homSquare_iff :
    HomSquare adj ξ ζ ↔ ∀ (c : C) (d : D) (f : F.obj c ⟶ d),
      T.map (adj.homEquiv c d f) ≫ ζ.inv.app d =
        adj.homEquiv (T.obj c) (T'.obj d) (ξ.hom.app c ≫ T'.map f) :=
  Iff.rfl

/-- `f ⊣ g` is an adjunction in the 2-category `Trans` with unit and counit those of `adj` if and
only if some transadjunction has these as underlying transformations. -/
theorem CatWithTranslation.isAdjunctionInTrans_iff_exists {X Y : CatWithTranslation} {f : X ⟶ Y}
    {g : Y ⟶ X} {adj : f.hom.F ⊣ g.hom.F} :
    IsAdjunctionInTrans f g adj ↔
      ∃ A : Transadjunction f g, A.unit.hom.τ = adj.unit ∧ A.counit.hom.τ = adj.counit :=
  Iff.rfl

end Trans

open Limits Pretriangulated in
/-- A family of morphisms is trinatural if and only if for every distinguished
triangle the ladder between its images commutes. -/
theorem isTrinatural_iff_forall_distTriang [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasShift D ℤ] {F G : C ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] {η : ∀ A : C, F.obj A ⟶ G.obj A} :
    IsTrinatural F G η ↔ ∀ T ∈ distTriang C,
      F.map T.mor₁ ≫ η T.obj₂ = η T.obj₁ ≫ G.map T.mor₁ ∧
      F.map T.mor₂ ≫ η T.obj₃ = η T.obj₂ ≫ G.map T.mor₂ ∧
      (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (η T.obj₁)⟦(1 : ℤ)⟧' =
        η T.obj₃ ≫ G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ := Iff.rfl

/-- `f ⊣ g` is an adjunction in the 2-category `Triang` with unit and counit those of `adj` if and
only if some triadjunction has these as underlying transformations. -/
theorem Triang.isAdjunctionInTriang_iff_exists {X Y : TriangCat} {f : X ⟶ Y} {g : Y ⟶ X}
    {adj : f.F ⊣ g.F} :
    IsAdjunctionInTriang f g adj ↔
      ∃ A : Triadjunction f g, A.unit.τ = adj.unit ∧ A.counit.τ = adj.counit :=
  Iff.rfl

/-- `X` lies in the localizing closure of `P` if and only if it lies in every localizing property
which contains `P`. -/
theorem ObjectProperty.localizingClosure_iff [Limits.HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : ObjectProperty C} {X : C} :
    localizingClosure.{w} P X ↔
      ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
        (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → P ≤ Q → Q X :=
  Iff.rfl

end DCAG.CategoricalPreliminaries
