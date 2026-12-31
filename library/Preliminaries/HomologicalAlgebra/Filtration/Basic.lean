/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Filtration/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Filtered objects

A filtration of `X` indexed by a category `I` is a functor from `I` to the subobjects of `X`. A
decreasing filtration indexed by `ℤ` is the case `I = ℤᵒᵖ`.

## Main definitions

* `CategoryTheory.Filtration.step`: the inclusion `F^iX ⟶ F^jX` for `i ⟶ j`.
* `CategoryTheory.Filtration.ofAntitone`: the filtration given by a decreasing family of subobjects.
* `CategoryTheory.FilteredObject.ofTopFunctor`, `CategoryTheory.FilteredObject.ofBotFunctor`: the
  trivial filtrations, right and left adjoint to the forgetful functor.

## Main results

* `CategoryTheory.FilteredObject.isIso_iff_isStrictHom`: a morphism of filtered objects is an
  isomorphism if and only if it is strict and an isomorphism of the underlying objects.

## References

* [Stacks Project, Tag 0121](https://stacks.math.columbia.edu/tag/0121)
-/

@[expose] public section

add_to_stacks 0121 "(1) for an arbitrary index category `I`; the tag is `I := ℤᵒᵖ`"
  CategoryTheory.Filtration
add_to_stacks 0121 "(2) filtered objects of an arbitrary category" CategoryTheory.FilteredObject
add_to_stacks 0121 "(3) morphisms of filtered objects, as `φ` together with the maps `F^iA ⟶ F^iB`"
  CategoryTheory.FilteredObject.Hom
add_to_stacks 0121 "(4) the category `Fil(𝒜)`" CategoryTheory.FilteredObject.instCategory
add_to_stacks 0121 "the forgetful functor `Fil(𝒜) ⥤ 𝒜`" CategoryTheory.FilteredObject.forget

namespace CategoryTheory

open Limits Opposite

variable {C : Type*} [Category* C] {I : Type*} [Category* I] {J : Type*} [Category* J]

namespace Filtration

variable {X : C}

/-- The map `F^iX ⟶ F^jX` followed by the inclusion `F^jX ⟶ X` is the inclusion `F^iX ⟶ X`. -/
@[reassoc]
lemma diagram_map_comp_ι_app (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    F.diagram.map f ≫ F.ι.app j = F.ι.app i := by
  simpa using F.ι.naturality f

/-- The transition maps of a filtration are monomorphisms. -/
instance (F : Filtration X I) {i j : I} (f : i ⟶ j) : Mono (F.diagram.map f) :=
  mono_of_mono_fac (F.diagram_map_comp_ι_app f)

/-- The map `F^iX ⟶ F^jX` of a filtration for `i ⟶ j`. -/
def step (F : Filtration X I) {i j : I} (f : i ⟶ j) : F.obj i ⟶ F.obj j :=
  F.diagram.map f

/-- The step `F^iX ⟶ F^jX` followed by the inclusion `F^jX ⟶ X` is the inclusion `F^iX ⟶ X`. -/
@[reassoc (attr := simp)]
lemma step_comp_ι_app (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    F.step f ≫ F.ι.app j = F.ι.app i :=
  F.diagram_map_comp_ι_app f

/-- The steps of a filtration are monomorphisms. -/
instance (F : Filtration X I) {i j : I} (f : i ⟶ j) : Mono (F.step f) :=
  inferInstanceAs (Mono (F.diagram.map f))

/-- The step in the form that `simp` gives for `F.diagram.map f`. -/
@[simp] lemma toMonoOver_map_hom_left (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    (F.toMonoOver.map f).hom.left = F.step f := rfl

/-- The filtration indexed by `ℤᵒᵖ` given by a decreasing family of subobjects. -/
@[implicit_reducible,
  stacks 0121 "(1) a decreasing family of subobjects, as a filtration indexed by `ℤᵒᵖ`"]
noncomputable def ofAntitone (F : ℤ → Subobject X) (hF : Antitone F) : Filtration X ℤᵒᵖ where
  toMonoOver :=
    { obj n := ⟨Over.mk (F n.unop).arrow, inferInstanceAs (Mono (F n.unop).arrow)⟩
      map f := MonoOver.homMk (Subobject.ofLE _ _ (hF (leOfHom f.unop))) (Subobject.ofLE_arrow _)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

/-- The inclusion of the `n`-th step of `ofAntitone F hF` is the arrow of `F n`. -/
@[simp]
lemma ofAntitone_ι_app (F : ℤ → Subobject X) (hF : Antitone F) (n : ℤ) :
    (ofAntitone F hF).ι.app (op n) = (F n).arrow := rfl

/-- The filtration `F^iX = X`. -/
@[implicit_reducible]
def top (X : C) : Filtration X I :=
  ⟨(Functor.const I).obj ⟨Over.mk (𝟙 X), inferInstanceAs (Mono (𝟙 X))⟩⟩

/-- The inclusions of the steps of the filtration `F^iX = X` are identities. -/
@[simp] lemma top_ι_app (X : C) (i : I) : (top (I := I) X).ι.app i = 𝟙 X := rfl

/-- The steps of the filtration `F^iX = X` in the form that `simp` gives for `F.obj i`. -/
@[simp] lemma top_toMonoOver_obj_obj_left (X : C) (i : I) :
    ((top (I := I) X).toMonoOver.obj i).obj.left = X := rfl

section Bot

variable [HasInitial C] [InitialMonoClass C]

/-- The filtration `F^iX = ⊥`. -/
@[implicit_reducible]
noncomputable def bot (X : C) : Filtration X I :=
  ⟨(Functor.const I).obj ⟨Over.mk (initial.to X), inferInstanceAs (Mono (initial.to X))⟩⟩

/-- The inclusions of the steps of the filtration `F^iX = ⊥` are the morphisms from the initial
object. -/
@[simp] lemma bot_ι_app (X : C) (i : I) : (bot (I := I) X).ι.app i = initial.to X := rfl

/-- The steps of the filtration `F^iX = ⊥` in the form that `simp` gives for `F.obj i`. -/
@[simp] lemma bot_toMonoOver_obj_obj_left (X : C) (i : I) :
    ((bot (I := I) X).toMonoOver.obj i).obj.left = ⊥_ C := rfl

end Bot

end Filtration

namespace FilteredObject

variable {A B : FilteredObject C I}

/-- The level maps of a morphism of filtered objects commute with the steps. -/
@[reassoc (attr := simp)]
lemma step_natTrans_app (φ : A ⟶ B) {i j : I} (f : i ⟶ j) :
    A.filtration.step f ≫ φ.natTrans.app j = φ.natTrans.app i ≫ B.filtration.step f :=
  φ.natTrans.naturality f

/-- Morphisms of filtered objects are determined by their underlying morphisms. -/
instance : (forget (C := C) (I := I)).Faithful where
  map_injective h := hom_ext h

/-- The object `W` with the filtration `F^iW = W`. Reducible, so that its fields are seen by
`simp`. -/
abbrev ofTop (W : C) : FilteredObject C I := ⟨W, Filtration.top W⟩

/-- The functor that maps `W` to `W` with the filtration `F^iW = W`. -/
@[implicit_reducible, simps! obj map_hom map_natTrans_app]
def ofTopFunctor : C ⥤ FilteredObject C I where
  obj W := ofTop W
  map g := homMk g (fun _ ↦ g) (fun _ ↦ (Category.comp_id g).trans (Category.id_comp g).symm)

/-- The functor `ofTopFunctor` is right adjoint to the forgetful functor. -/
def forgetAdjOfTop : (forget (C := C) (I := I)) ⊣ ofTopFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv A _ :=
        { toFun g := homMk g (fun i ↦ A.filtration.ι.app i ≫ g) (fun _ ↦ Category.comp_id _)
          invFun φ := φ.hom
          left_inv _ := rfl
          right_inv _ := hom_ext rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := hom_ext rfl }

/-- The unit of `forgetAdjOfTop` is the identity on the underlying objects. -/
@[simp] lemma forgetAdjOfTop_unit_app_hom (A : FilteredObject C I) :
    ((forgetAdjOfTop (C := C) (I := I)).unit.app A).hom = 𝟙 A.X := rfl

/-- The counit of `forgetAdjOfTop` at `W` is the identity. -/
@[simp] lemma forgetAdjOfTop_counit_app (W : C) :
    (forgetAdjOfTop (C := C) (I := I)).counit.app W = 𝟙 W := rfl

/-- The forgetful functor from filtered objects is a left adjoint. -/
instance : (forget (C := C) (I := I)).IsLeftAdjoint := forgetAdjOfTop.isLeftAdjoint

section Bot

variable [HasInitial C] [InitialMonoClass C]

/-- The object `W` with the filtration `F^iW = ⊥`. Reducible, so that its fields are seen by
`simp`. -/
noncomputable abbrev ofBot (W : C) : FilteredObject C I := ⟨W, Filtration.bot W⟩

/-- The functor that maps `W` to `W` with the filtration `F^iW = ⊥`. -/
@[implicit_reducible, simps! obj map_hom map_natTrans_app]
noncomputable def ofBotFunctor : C ⥤ FilteredObject C I where
  obj W := ofBot W
  map g := homMk g (fun _ ↦ 𝟙 _) (fun _ ↦ initial.hom_ext _ _)

/-- The functor `ofBotFunctor` is left adjoint to the forgetful functor. -/
noncomputable def ofBotAdjForget : ofBotFunctor ⊣ (forget (C := C) (I := I)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun φ := φ.hom
          invFun g := homMk g (fun _ ↦ initial.to _) (fun _ ↦ initial.hom_ext _ _)
          left_inv _ := hom_ext rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := hom_ext rfl
      homEquiv_naturality_right _ _ := rfl }

/-- The unit of `ofBotAdjForget` at `W` is the identity. -/
@[simp] lemma ofBotAdjForget_unit_app (W : C) :
    (ofBotAdjForget (C := C) (I := I)).unit.app W = 𝟙 W := rfl

/-- The counit of `ofBotAdjForget` is the identity on the underlying objects. -/
@[simp] lemma ofBotAdjForget_counit_app_hom (A : FilteredObject C I) :
    ((ofBotAdjForget (C := C) (I := I)).counit.app A).hom = 𝟙 A.X := rfl

/-- The forgetful functor from filtered objects is a right adjoint. -/
instance : (forget (C := C) (I := I)).IsRightAdjoint := ofBotAdjForget.isRightAdjoint

end Bot

/-- The morphism underlying an isomorphism of filtered objects is an isomorphism. -/
theorem isIso_hom_of_isIso (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget (C := C) (I := I)).map f))

/-- A morphism of filtered objects is an isomorphism if and only if it is one on the underlying
objects and on every step. -/
lemma isIso_iff (f : A ⟶ B) : IsIso f ↔ IsIso f.hom ∧ ∀ i, IsIso (f.natTrans.app i) := by
  refine ⟨fun _ ↦ ⟨isIso_hom_of_isIso f, fun i ↦ ⟨(inv f).natTrans.app i, ?_, ?_⟩⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  · rw [← NatTrans.comp_app, ← comp_natTrans, IsIso.hom_inv_id, id_natTrans, NatTrans.id_app]
  · rw [← NatTrans.comp_app, ← comp_natTrans, IsIso.inv_hom_id, id_natTrans, NatTrans.id_app]
  · have e : f = (isoMk (asIso f.hom) (fun i ↦ asIso (f.natTrans.app i))
        (fun i ↦ by rw [asIso_hom, asIso_hom]; exact f.comm i)).hom :=
      hom_ext rfl
    rw [e]; infer_instance

/-- A morphism of filtered objects is an isomorphism if and only if it is strict, that is
`F^iA = f⁻¹(F^iB)` for all `i`, and an isomorphism of the underlying objects. -/
lemma isIso_iff_isStrictHom (f : A ⟶ B) : IsIso f ↔ IsIso f.hom ∧ IsStrictHom f := by
  rw [isIso_iff]
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ⟨fun i ↦ IsPullback.of_horiz_isIso ⟨f.comm i⟩⟩,
    fun h i ↦ (h.isPullback i).isIso_fst_of_isIso⟩

/-- An isomorphism of filtered objects is strict. -/
instance isStrictHom_of_isIso (f : A ⟶ B) [IsIso f] : IsStrictHom f :=
  ((isIso_iff_isStrictHom f).1 ‹_›).2

end FilteredObject

end CategoryTheory
