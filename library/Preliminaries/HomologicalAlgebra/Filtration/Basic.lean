/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Filtration/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
import Preliminaries.Tags.StacksAttribute

/-! # Filtered objects

Stacks 0121 defines, for an abelian category `𝒜`, a decreasing filtration on an object `A` as
a family `(F^nA)_{n ∈ ℤ}` of subobjects with `F^{n+1}A ⊆ F^nA`, the category `Fil(𝒜)` of
filtered objects, and the induced, quotient, finite, separated and exhaustive filtrations.

Mathlib's `CategoryTheory.Filtration X I` is a filtration on `X` indexed by an arbitrary
category `I`: a functor `I ⥤ MonoOver X`, so that the steps and their inclusions into `X` are
bundled together and functorial in the index. `CategoryTheory.FilteredObject C I` is the
category of filtered objects of an arbitrary category `C`, with `FilteredObject.Hom` the
morphisms `φ : A ⟶ B` together with the induced maps `F^iA ⟶ F^iB`. Stacks' decreasing
`ℤ`-filtrations are the case `I := ℤᵒᵖ`: for `h : n ≤ m` the arrow `opHomOfLE h : op m ⟶ op n`
is sent to the inclusion `F^mA ⟶ F^nA`. (The index category `ℤᵒᵈ` would serve equally well;
`FilteredObject.opEquivOd` passes between the two conventions.)

This file adds the Stacks-facing vocabulary on top of the Mathlib definitions.

* `Filtration.subobject F i : Subobject X` is the `i`-th step as a subobject, and
  `Filtration.antitone` is the decreasing condition of 0121(1). Conversely
  `Filtration.ofAntitone` turns an antitone family `ℤ → Subobject X` into a filtration.
* `FilteredObject.factors` and `FilteredObject.homMk'` are the two directions of 0121(3): a
  morphism `φ : A ⟶ B` of `C` is a morphism of filtered objects if and only if
  `φ(F^iA) ⊆ F^iB` for all `i`; `FilteredObject.exists_subobject_le` is the first direction in
  the language of the image functor `Subobject.exists`.
* `Filtration.pullback` and `Filtration.pushforward` are the induced filtration
  `F^nX = X ∩ F^nA` of 0121(5) and the quotient filtration `F^nY = π(F^nA)` of 0121(6),
  defined along an arbitrary morphism rather than only a monomorphism or an epimorphism.
* `Filtration.HasInter`, `Filtration.HasUnion`, `Filtration.IsSeparated` and
  `Filtration.IsExhaustive` are 0121(8)-(9), phrased in the lattice `Subobject X`; finiteness,
  0121(7), lives in `StacksCore.CategoryTheory.Filtration.Finite`.
* `Filtration.step` is the inclusion `F^iX ⟶ F^jX` along an index arrow `i ⟶ j`;
  `FilteredObject.eval i` is the functor `A ↦ F^iA`; `FilteredObject.pullbackObj`/`pullbackHom`
  and `pushforwardObj`/`pushforwardHom` package the induced and quotient filtrations of 0121(5),(6)
  as filtered objects with their canonical morphisms.
* `Filtration.reindex` and `FilteredObject.reindex` reindex along a functor of index
  categories; `FilteredObject.reindexEquivalence` does so along an equivalence.
* `FilteredObject.forgetAdjOfTop` and `ofBotAdjForget` are the adjunctions `ofBot ⊣ forget ⊣ ofTop`
  with the trivially filtered objects `ofTop W` (steps `W`) and `ofBot W` (steps `⊥`, when `C` has
  an initial object with mono initial morphisms); hence the forgetful functor preserves all
  colimits and, under that hypothesis, all limits, in particular epimorphisms and monomorphisms,
  and being faithful it reflects both. This is the remark after 0121: a morphism of filtered
  objects is a monomorphism (epimorphism) if and only if its underlying morphism is
  (`forget.mono_map_iff_mono`, `forget.epi_map_iff_epi`); `mono_of_mono_hom` and `epi_of_epi_hom`
  are the reflection direction spelled on `f.hom`.
* `FilteredObject.isIso_iff` and `isIso_iff_isStrictHom`: a morphism of filtered objects is an
  isomorphism if and only if its underlying morphism and all its level maps `F^iA ⟶ F^iB` are,
  equivalently if and only if its underlying morphism is an isomorphism and it is cartesian
  (`IsStrictHom`); in particular isomorphisms are cartesian (`isStrictHom_of_isIso`). Cartesian
  morphisms are stable under base change once the fibre product is computed both on the
  underlying objects and on every step (`isStrictHom_of_isPullback`, by pasting).
* Functoriality of the induced and quotient filtrations in a commutative square over a morphism
  `u : A' ⟶ A` of filtered objects: `FilteredObject.pullbackMap : pullbackObj A' m' ⟶ pullbackObj
  A m` (cartesian when `u` is, `isStrictHom_pullbackMap`; an isomorphism over isomorphisms,
  `pullbackMapIso`) and `FilteredObject.pushforwardMap : pushforwardObj A' e' ⟶ pushforwardObj A
  e`, and the inclusion
  `pullbackObjHom : pullbackObj A (k ≫ n) ⟶ pullbackObj A n` of `X ⊆ Y ⊆ A` with their induced
  filtrations, which is cartesian (`isStrictHom_pullbackObjHom`), as is `pullbackHom A m`
  (`isStrictHom_pullbackHom`). Cartesian morphisms cancel on the right (`isStrictHom_of_comp`).
  This is the vocabulary of Stacks 0129 (`StacksCore.CategoryTheory.Filtration.Subquotient`).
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

/-- The transition map `F^iX ⟶ F^jX` followed by the inclusion `F^jX ⟶ X` is the inclusion
`F^iX ⟶ X`. -/
@[reassoc]
lemma diagram_map_comp_ι_app (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    F.diagram.map f ≫ F.ι.app j = F.ι.app i := by
  simpa using F.ι.naturality f

/-- The transition maps of a filtration are monomorphisms. -/
instance (F : Filtration X I) {i j : I} (f : i ⟶ j) : Mono (F.diagram.map f) :=
  mono_of_mono_fac (F.diagram_map_comp_ι_app f)

/-- The step morphism `F^iX ⟶ F^jX` of a filtration along an index arrow `f : i ⟶ j`. This is
`F.diagram.map f`, wrapped in a definition so that `simp` does not unfold it through
`Functor.comp_map`; conversely `simp` folds `F.diagram.map f` back into `F.step f` through
`toMonoOver_map_hom_left`. -/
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

/-- The step in the form `simp` produces after unfolding `diagram` (through `Functor.comp_map` and
`Over.forget_map`); folding it back lets the `step` lemmas fire. -/
@[simp] lemma toMonoOver_map_hom_left (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    (F.toMonoOver.map f).hom.left = F.step f := rfl

/-- Stacks 0121(1), conversely: a decreasing family `F : ℤ → Subobject X` of subobjects is a
filtration indexed by `ℤᵒᵖ`, whose `n`-th step is (the underlying object of) `F n`. -/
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

/-- The trivial filtration `F^iX = X`. -/
@[implicit_reducible]
def top (X : C) : Filtration X I :=
  ⟨(Functor.const I).obj ⟨Over.mk (𝟙 X), inferInstanceAs (Mono (𝟙 X))⟩⟩

/-- The inclusions of the steps of the trivial filtration `F^iX = X` are identities. -/
@[simp] lemma top_ι_app (X : C) (i : I) : (top (I := I) X).ι.app i = 𝟙 X := rfl

/-- The steps of the trivial filtration `F^iX = X`, in the form `simp` produces after unfolding
`diagram`; this lets `simp` close goals about `(top X).ι.app i`. -/
@[simp] lemma top_toMonoOver_obj_obj_left (X : C) (i : I) :
    ((top (I := I) X).toMonoOver.obj i).obj.left = X := rfl

section Bot

variable [HasInitial C] [InitialMonoClass C]

/-- The trivial filtration `F^iX = ⊥`. -/
@[implicit_reducible]
noncomputable def bot (X : C) : Filtration X I :=
  ⟨(Functor.const I).obj ⟨Over.mk (initial.to X), inferInstanceAs (Mono (initial.to X))⟩⟩

/-- The inclusions of the steps of the trivial filtration `F^iX = ⊥` are the morphisms out of
the initial object. -/
@[simp] lemma bot_ι_app (X : C) (i : I) : (bot (I := I) X).ι.app i = initial.to X := rfl

/-- The steps of the trivial filtration `F^iX = ⊥`, in the form `simp` produces after unfolding
`diagram`; this lets `simp` close goals about `(bot X).ι.app i`. -/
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

/-- `W` with the trivial filtration `F^iW = W`. -/
abbrev ofTop (W : C) : FilteredObject C I := ⟨W, Filtration.top W⟩

/-- The trivial filtration `F^iW = W`, as a functor `C ⥤ FilteredObject C I`; it is right adjoint
to the forgetful functor (`forgetAdjOfTop`). -/
@[implicit_reducible, simps! obj map_hom map_natTrans_app]
def ofTopFunctor : C ⥤ FilteredObject C I where
  obj W := ofTop W
  map g := homMk g (fun _ => g) (fun _ => (Category.comp_id g).trans (Category.id_comp g).symm)

/-- `forget ⊣ ofTopFunctor`: a morphism `A ⟶ ofTop W` of filtered objects is just a morphism
`A.X ⟶ W`. Hence the forgetful functor is a left adjoint and preserves epimorphisms and all
colimits; being faithful it also reflects epimorphisms. This is the remark after Stacks 0121: a
morphism of filtered objects is an epimorphism if and only if its underlying morphism is, for
filtered objects of any category. -/
def forgetAdjOfTop : (forget (C := C) (I := I)) ⊣ ofTopFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv A _ :=
        { toFun g := homMk g (fun i => A.filtration.ι.app i ≫ g) (fun _ => Category.comp_id _)
          invFun φ := φ.hom
          left_inv _ := rfl
          right_inv _ := hom_ext rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := hom_ext rfl }

/-- The unit of `forgetAdjOfTop` at `A` has identity underlying morphism. -/
@[simp] lemma forgetAdjOfTop_unit_app_hom (A : FilteredObject C I) :
    ((forgetAdjOfTop (C := C) (I := I)).unit.app A).hom = 𝟙 A.X := rfl

/-- The counit of `forgetAdjOfTop` at `W` is the identity. -/
@[simp] lemma forgetAdjOfTop_counit_app (W : C) :
    (forgetAdjOfTop (C := C) (I := I)).counit.app W = 𝟙 W := rfl

/-- The forgetful functor from filtered objects is a left adjoint. -/
instance : (forget (C := C) (I := I)).IsLeftAdjoint := forgetAdjOfTop.isLeftAdjoint

section Bot

variable [HasInitial C] [InitialMonoClass C]

/-- `W` with the trivial filtration `F^iW = ⊥`. -/
noncomputable abbrev ofBot (W : C) : FilteredObject C I := ⟨W, Filtration.bot W⟩

/-- The trivial filtration `F^iW = ⊥`, as a functor `C ⥤ FilteredObject C I`; it is left adjoint
to the forgetful functor (`ofBotAdjForget`). -/
@[implicit_reducible, simps! obj map_hom map_natTrans_app]
noncomputable def ofBotFunctor : C ⥤ FilteredObject C I where
  obj W := ofBot W
  map g := homMk g (fun _ => 𝟙 _) (fun _ => initial.hom_ext _ _)

/-- `ofBotFunctor ⊣ forget`: a morphism `ofBot W ⟶ A` of filtered objects is just a morphism
`W ⟶ A.X`. Hence the forgetful functor is a right adjoint and preserves monomorphisms and all
limits; being faithful it also reflects monomorphisms. This is the remark after Stacks 0121: a
morphism of filtered objects is a monomorphism if and only if its underlying morphism is. Only an
initial object with mono initial morphisms is needed (for instance a zero object). -/
noncomputable def ofBotAdjForget : ofBotFunctor ⊣ (forget (C := C) (I := I)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun φ := φ.hom
          invFun g := homMk g (fun _ => initial.to _) (fun _ => initial.hom_ext _ _)
          left_inv _ := hom_ext rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := hom_ext rfl
      homEquiv_naturality_right _ _ := rfl }

/-- The unit of `ofBotAdjForget` at `W` is the identity. -/
@[simp] lemma ofBotAdjForget_unit_app (W : C) :
    (ofBotAdjForget (C := C) (I := I)).unit.app W = 𝟙 W := rfl

/-- The counit of `ofBotAdjForget` at `A` has identity underlying morphism. -/
@[simp] lemma ofBotAdjForget_counit_app_hom (A : FilteredObject C I) :
    ((ofBotAdjForget (C := C) (I := I)).counit.app A).hom = 𝟙 A.X := rfl

/-- The forgetful functor from filtered objects is a right adjoint. -/
instance : (forget (C := C) (I := I)).IsRightAdjoint := ofBotAdjForget.isRightAdjoint

end Bot

/-- The forgetful functor preserves isomorphisms: `IsIso f → IsIso f.hom`. This is Mathlib's
`forget.map_isIso` spelled on `f.hom`; not an instance, so that `f.hom`-level facts are derived
from `forget` explicitly. -/
theorem isIso_hom_of_isIso (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget (C := C) (I := I)).map f))

/-- A morphism of filtered objects is an isomorphism if and only if its underlying morphism and
all of its level maps `F^iA ⟶ F^iB` are isomorphisms. -/
lemma isIso_iff (f : A ⟶ B) : IsIso f ↔ IsIso f.hom ∧ ∀ i, IsIso (f.natTrans.app i) := by
  refine ⟨fun _ => ⟨isIso_hom_of_isIso f, fun i => ⟨(inv f).natTrans.app i, ?_, ?_⟩⟩,
    fun ⟨_, _⟩ => ?_⟩
  · rw [← NatTrans.comp_app, ← comp_natTrans, IsIso.hom_inv_id, id_natTrans, NatTrans.id_app]
  · rw [← NatTrans.comp_app, ← comp_natTrans, IsIso.inv_hom_id, id_natTrans, NatTrans.id_app]
  · have e : f = (isoMk (asIso f.hom) (fun i => asIso (f.natTrans.app i))
        (fun i => by rw [asIso_hom, asIso_hom]; exact f.comm i)).hom :=
      hom_ext rfl
    rw [e]; infer_instance

/-- A morphism of filtered objects is an isomorphism if and only if its underlying morphism is
an isomorphism and it is strict in Mathlib's cartesian sense, `F^iA = f⁻¹(F^iB)` for all `i`. -/
lemma isIso_iff_isStrictHom (f : A ⟶ B) : IsIso f ↔ IsIso f.hom ∧ IsStrictHom f := by
  rw [isIso_iff]
  refine and_congr_right fun _ => ⟨fun _ => ⟨fun i => IsPullback.of_horiz_isIso ⟨f.comm i⟩⟩,
    fun h i => (h.isPullback i).isIso_fst_of_isIso⟩

/-- Isomorphisms of filtered objects are cartesian. -/
instance isStrictHom_of_isIso (f : A ⟶ B) [IsIso f] : IsStrictHom f :=
  ((isIso_iff_isStrictHom f).1 ‹_›).2

end FilteredObject

end CategoryTheory
