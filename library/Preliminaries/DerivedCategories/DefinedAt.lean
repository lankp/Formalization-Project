/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/DefinedAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Preliminaries.Categories.EssentiallyConstant.Transport
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Filtered.Basic
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Objects at which a derived functor is defined

Let `F : 𝒟 ⥤ 𝒟'` be a functor and `W` a class of morphisms of `𝒟`.

## Main definitions

* `CategoryTheory.Functor.IsRightDerivedValueAt`: a cocone on the ind-object `(X ⟶ X') ↦ F(X')`,
  over the morphisms in `W`, that exhibits its vertex as `RF(X)`.
* `CategoryTheory.Functor.IsLeftDerivedValueAt`: the dual notion for `LF`.
* `CategoryTheory.Functor.IsRightDerivable`: `RF` is defined at every object.
* `CategoryTheory.Functor.ComputesRightDerived`: `F(X) ⟶ RF(X)` is an isomorphism.
* `CategoryTheory.Functor.ComputesLeftDerived`: `LF(X) ⟶ F(X)` is an isomorphism.
* `CategoryTheory.MorphismProperty.underEquivStructuredArrow`: two descriptions of the category of
  morphisms `X ⟶ X'` in `W`.
* `CategoryTheory.Functor.IsRightDerivedValueAt.isColimit`: a value of `RF` is a colimit of the
  ind-object.

## References

* [Stacks Project, Tag 05PU](https://stacks.math.columbia.edu/tag/05PU)
* [Stacks Project, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9)
* [Stacks Project, Tag 05SV](https://stacks.math.columbia.edu/tag/05SV)
* [Stacks Project, Tag 05SX](https://stacks.math.columbia.edu/tag/05SX)
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- The cocone `c` on the ind-object `(X ⟶ X') ↦ F(X')`, over the morphisms in `W`, exhibits its
vertex as the value `RF(X)` of the right derived functor: the ind-object is essentially constant
with this value. -/
@[stacks 05S9, sga "4 XVII 1.2.1" "(ii)", sga "4 XVII 5.5.5" "right derivable at K"]
def IsRightDerivedValueAt (F : D ⥤ D') (W : MorphismProperty D) (X : D)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) : Prop :=
  ∃ (s₀ : W.Under ⊤ X) (r : c.pt ⟶ F.obj s₀.right),
    r ≫ c.ι.app s₀ = 𝟙 c.pt ∧
      ∀ s : W.Under ⊤ X, ∃ (t : W.Under ⊤ X) (u : s ⟶ t) (v : s₀ ⟶ t),
        F.map u.right = c.ι.app s ≫ r ≫ F.map v.right

/-- The cone `c` on the pro-object `(X' ⟶ X) ↦ F(X')`, over the morphisms in `W`, exhibits its
vertex as the value `LF(X)` of the left derived functor: the pro-object is essentially constant with
this value. -/
@[stacks 05S9, sga "4 XVII 5.5.5" "left derivable at K"]
def IsLeftDerivedValueAt (F : D ⥤ D') (W : MorphismProperty D) (X : D)
    (c : Cone (MorphismProperty.Over.forget W ⊤ X ⋙ Over.forget X ⋙ F)) : Prop :=
  ∃ (s₀ : W.Over ⊤ X) (r : F.obj s₀.left ⟶ c.pt),
    c.π.app s₀ ≫ r = 𝟙 c.pt ∧
      ∀ s : W.Over ⊤ X, ∃ (t : W.Over ⊤ X) (u : t ⟶ s) (v : t ⟶ s₀),
        F.map u.left = F.map v.left ≫ r ≫ c.π.app s

end CategoryTheory.Functor

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- The right derived functor of `F` with respect to `W` is defined at every object. -/
@[stacks 05SV, sga "4 XVII 1.2.1" "(iii)"]
abbrev IsRightDerivable (F : D ⥤ D') (W : MorphismProperty D) : Prop :=
  ∀ X : D, ∃ c, F.IsRightDerivedValueAt W X c

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- The object `X` computes the right derived functor of `F`: it is defined at `X`, and the morphism
`F(X) ⟶ RF(X)` is an isomorphism. -/
@[stacks 05SX, sga "4 XVII 1.2.1", sga "4 XVII 5.5.5"]
abbrev ComputesRightDerived (F : D ⥤ D') (W : MorphismProperty D)
    [W.ContainsIdentities] (X : D) : Prop :=
  ∃ c, F.IsRightDerivedValueAt W X c ∧
    IsIso (c.ι.app (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)))

/-- The object `X` computes the left derived functor of `F`: it is defined at `X`, and the morphism
`LF(X) ⟶ F(X)` is an isomorphism. -/
@[stacks 05SX, sga "4 XVII 5.5.5"]
abbrev ComputesLeftDerived (F : D ⥤ D') (W : MorphismProperty D)
    [W.ContainsIdentities] (X : D) : Prop :=
  ∃ c, F.IsLeftDerivedValueAt W X c ∧
    IsIso (c.π.app (MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)))

end CategoryTheory.Functor

namespace CategoryTheory.MorphismProperty

open Limits

universe v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] (W : MorphismProperty D)

/-- If `W` has a left calculus of fractions, then the category of morphisms `X ⟶ X'` in `W` is
filtered. -/
@[sga "4 VI 6.5" "more general"]
theorem isFiltered_under_of_hasLeftCalculusOfFractions [W.HasLeftCalculusOfFractions] (X : D) :
    IsFiltered (W.Under ⊤ X) := by
  have : IsFilteredOrEmpty (W.Under ⊤ X) := by
    constructor
    · intro A B
      obtain ⟨q, hq⟩ := (RightFraction.mk A.hom A.prop B.hom).exists_leftFraction
      exact ⟨Under.mk ⊤ (B.hom ≫ q.s) (W.comp_mem _ _ B.prop q.hs),
        Under.homMk q.f hq.symm, Under.homMk q.s rfl, trivial⟩
    · intro A B a b
      obtain ⟨V, t, ht, hab⟩ := HasLeftCalculusOfFractions.ext a.right b.right A.hom A.prop
        (by rw [Under.w a, Under.w b])
      exact ⟨Under.mk ⊤ (B.hom ≫ t) (W.comp_mem _ _ B.prop ht), Under.homMk t rfl,
        Under.Hom.ext hab⟩
  exact { nonempty := ⟨Under.mk ⊤ (𝟙 X) (W.id_mem X)⟩ }

/-- If `W` has a left calculus of fractions, then `X/W` is filtered. -/
instance [W.HasLeftCalculusOfFractions] (X : D) : IsFiltered (W.Under ⊤ X) :=
  W.isFiltered_under_of_hasLeftCalculusOfFractions X

/-- The functor from the category of morphisms `X ⟶ X'` in `W` to the full subcategory of
`CategoryTheory.Under X` of the morphisms in `W`. -/
@[simps]
def underToStructuredArrow (X : D) :
    W.Under ⊤ X ⥤ ObjectProperty.FullSubcategory (fun f : CategoryTheory.Under X ↦ W f.hom) where
  obj t := ⟨CategoryTheory.StructuredArrow.mk t.hom, t.prop⟩
  map f := ObjectProperty.homMk (CategoryTheory.StructuredArrow.homMk f.right (Under.w f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `underToStructuredArrow` is an equivalence of categories. -/
instance (X : D) : (W.underToStructuredArrow X).IsEquivalence where
  faithful := ⟨fun h ↦ Under.Hom.ext (congrArg (fun g ↦ g.hom.right) h)⟩
  full := ⟨fun f ↦ ⟨Under.homMk f.hom.right (CategoryTheory.StructuredArrow.w f.hom), rfl⟩⟩
  essSurj := ⟨fun t ↦ ⟨Under.mk ⊤ t.obj.hom t.property,
    ⟨ObjectProperty.isoMk _ (CategoryTheory.StructuredArrow.isoMk (Iso.refl _)
      (Category.comp_id _))⟩⟩⟩

/-- The category of morphisms `X ⟶ X'` in `W` is equivalent to the full subcategory of
`CategoryTheory.Under X` of the morphisms in `W`. -/
noncomputable def underEquivStructuredArrow (X : D) :
    W.Under ⊤ X ≌ ObjectProperty.FullSubcategory (fun f : CategoryTheory.Under X ↦ W f.hom) :=
  (W.underToStructuredArrow X).asEquivalence

section Diagrams

variable {X : D}

/-- The target of `MorphismProperty.Under.mk`. -/
@[simp]
lemma Under.mk_right {A : D} (f : X ⟶ A) (hf : W f) : (Under.mk ⊤ f hf).right = A :=
  rfl

variable {D' : Type*} [Category D'] (F : D ⥤ D')

/-- The value of the ind-object `(X ⟶ X') ↦ F(X')` on objects. -/
@[simp high]
lemma Under.forget_comp_forget_comp_obj (t : W.Under ⊤ X) :
    (Under.forget W ⊤ X ⋙ CategoryTheory.Under.forget X ⋙ F).obj t = F.obj t.right :=
  rfl

/-- The value of the ind-object `(X ⟶ X') ↦ F(X')` on morphisms. -/
@[simp high]
lemma Under.forget_comp_forget_comp_map {s t : W.Under ⊤ X} (u : s ⟶ t) :
    (Under.forget W ⊤ X ⋙ CategoryTheory.Under.forget X ⋙ F).map u = F.map u.right :=
  rfl

/-- The value of the pro-object `(X' ⟶ X) ↦ F(X')` on objects. -/
@[simp high]
lemma Over.forget_comp_forget_comp_obj (t : W.Over ⊤ X) :
    (Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F).obj t = F.obj t.left :=
  rfl

/-- The value of the pro-object `(X' ⟶ X) ↦ F(X')` on morphisms. -/
@[simp high]
lemma Over.forget_comp_forget_comp_map {s t : W.Over ⊤ X} (u : s ⟶ t) :
    (Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F).map u = F.map u.left :=
  rfl

end Diagrams

end CategoryTheory.MorphismProperty

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
  (F : D ⥤ D') (W : MorphismProperty D) (X : D)

/-- A cocone exhibits its vertex as `RF(X)` if and only if the ind-object is essentially constant
with this cocone. -/
theorem isRightDerivedValueAt_iff
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) :
    F.IsRightDerivedValueAt W X c ↔ ∃ s₀ r, EssentiallyConstantInd.IsEssentiallyConstantWith
      (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) c s₀ r :=
  ⟨fun ⟨s₀, r, h₁, h₂⟩ ↦ ⟨s₀, r, h₁, fun s ↦ (h₂ s).imp fun _ ↦ exists_comm.1⟩,
    fun ⟨s₀, r, h⟩ ↦ ⟨s₀, r, h.1, fun s ↦ (h.2 s).imp fun _ ↦ exists_comm.1⟩⟩

/-- The right derived functor of `F` is defined at `X` if and only if the ind-object
`(X ⟶ X') ↦ F(X')` is essentially constant. -/
theorem exists_isRightDerivedValueAt_iff :
    (∃ c, F.IsRightDerivedValueAt W X c) ↔ EssentiallyConstantInd.IsEssentiallyConstantInd
      (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, (F.isRightDerivedValueAt_iff W X c).1 hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, (F.isRightDerivedValueAt_iff W X c).2 hc⟩⟩

/-- The object `X` computes the right derived functor of `F` if and only if the ind-object
`(X ⟶ X') ↦ F(X')` is essentially constant with a cocone that is an isomorphism at `𝟙 X`. -/
theorem computesRightDerived_iff [W.ContainsIdentities] :
    F.ComputesRightDerived W X ↔
      ∃ c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F),
        (∃ s₀ r, EssentiallyConstantInd.IsEssentiallyConstantWith _ c s₀ r) ∧
          IsIso (c.ι.app (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X))) :=
  exists_congr fun c ↦ and_congr_left' (F.isRightDerivedValueAt_iff W X c)

variable {F W X}

/-- A cocone that exhibits its vertex as `RF(X)` is a colimit of the ind-object. -/
noncomputable def IsRightDerivedValueAt.isColimit
    {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (h : F.IsRightDerivedValueAt W X c) : IsColimit c :=
  ((F.isRightDerivedValueAt_iff W X c).1 h).choose_spec.choose_spec.isColimit

end CategoryTheory.Functor
