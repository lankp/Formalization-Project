/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/UniverseLiftInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Abelian

/-!
# The universe lift of an injective abelian sheaf is injective

The universe lift of abelian sheaves is
`CategoryTheory.sheafCompose J AddCommGrpCat.uliftFunctor`. A subsheaf of a universe lift is a
universe lift, so Baer's criterion at a separator that is a universe lift shows that the functor
preserves injective objects.

## Main definitions

* `DCAG.Sheaves.UniverseLift.uliftSheafFunctor`: the universe lift of abelian sheaves.
* `DCAG.Sheaves.UniverseLift.uliftDescent`: for `α : S ⟶ Y ⋙ uliftFunctor`, the presheaf of the
  images of the sections of `S` in the sections of `Y`.

## Main results

* `DCAG.Sheaves.UniverseLift.exists_uliftDescent`: a monomorphism into the universe lift of an
  abelian sheaf is the universe lift of a monomorphism.
* `DCAG.Sheaves.UniverseLift.preservesInjectiveObjects_uliftSheafFunctor`: the universe lift
  preserves injective objects if some universe lift is a separator.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open ZeroObject

universe z s t v u

namespace DCAG.Sheaves.UniverseLift

variable {C : Type u} [Category.{v} C]

section Presheaves

variable {Y : Cᵒᵖ ⥤ AddCommGrpCat.{t}} {S : Cᵒᵖ ⥤ AddCommGrpCat.{max t s}}
  (α : S ⟶ Y ⋙ AddCommGrpCat.uliftFunctor.{s, t})

/-- The map on sections of `α : S ⟶ Y ⋙ uliftFunctor`, with values in the sections of `Y`. -/
def uliftDescentHom (U : Cᵒᵖ) : S.obj U →+ Y.obj U :=
  (AddEquiv.ulift (α := (Y.obj U : Type t))).toAddMonoidHom.comp (α.app U).hom

/-- `uliftDescentHom α U x` is the element of `Y.obj U` underlying `α.app U x`. -/
@[simp]
lemma uliftDescentHom_apply (U : Cᵒᵖ) (x : S.obj U) :
    uliftDescentHom α U x = (α.app U x).down := rfl

/-- The maps `uliftDescentHom α` commute with the restriction maps of `S` and `Y`. -/
lemma uliftDescentHom_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (x : S.obj U) :
    uliftDescentHom α V (S.map f x) = Y.map f (uliftDescentHom α U x) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (α.naturality f) x)

/-- The image of the sections of `S` in the sections of `Y`. -/
def uliftDescentSubgroup (U : Cᵒᵖ) : AddSubgroup (Y.obj U) := (uliftDescentHom α U).range

/-- The restriction maps of `Y` carry the subgroups `uliftDescentSubgroup α` into each other. -/
lemma uliftDescentSubgroup_mem {U V : Cᵒᵖ} (f : U ⟶ V) {y : Y.obj U}
    (hy : y ∈ uliftDescentSubgroup α U) : Y.map f y ∈ uliftDescentSubgroup α V := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨S.map f x, uliftDescentHom_naturality α f x⟩

/-- The presheaf of the images of the sections of `S` in the sections of `Y`. -/
def uliftDescent : Cᵒᵖ ⥤ AddCommGrpCat.{t} where
  obj U := AddCommGrpCat.of (uliftDescentSubgroup α U)
  map {U _} f := AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨Y.map f (x : Y.obj U), uliftDescentSubgroup_mem α f x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  map_id U := by
    ext x
    exact congrArg (fun g : Y.obj U ⟶ Y.obj U ↦ (ConcreteCategory.hom g) (x : Y.obj U))
      (Y.map_id U)
  map_comp {U _ W} f g := by
    ext x
    exact congrArg (fun h : Y.obj U ⟶ Y.obj W ↦ (ConcreteCategory.hom h) (x : Y.obj U))
      (Y.map_comp f g)

/-- The inclusion of `uliftDescent α` into `Y`. -/
def uliftDescentInclusion : uliftDescent α ⟶ Y where
  app U := AddCommGrpCat.ofHom (uliftDescentSubgroup α U).subtype
  naturality _ _ _ := rfl

/-- The inclusion of `uliftDescent α` into `Y` is injective on sections. -/
lemma uliftDescentInclusion_injective (U : Cᵒᵖ) :
    Function.Injective ((uliftDescentInclusion α).app U) := fun _ _ h ↦ Subtype.ext h

variable (hα : ∀ U, Function.Injective (α.app U))

include hα

/-- If `α` is injective on sections, then so is `uliftDescentHom α`. -/
lemma uliftDescentHom_injective (U : Cᵒᵖ) : Function.Injective (uliftDescentHom α U) :=
  fun _ _ h ↦ hα U (ULift.down_injective h)

/-- If `α` is injective on sections, then the sections of `S` are the universe lift of those of
`uliftDescent α`. -/
def uliftDescentEquiv (U : Cᵒᵖ) :
    (S.obj U : Type (max t s)) ≃+
      ((uliftDescent α ⋙ AddCommGrpCat.uliftFunctor.{s, t}).obj U) :=
  (AddMonoidHom.ofInjective (uliftDescentHom_injective α hα U)).trans
    (AddEquiv.ulift (α := (uliftDescentSubgroup α U : Type t))).symm

/-- If `α` is injective on sections, then `S` is the universe lift of `uliftDescent α`. -/
def uliftDescentIso : S ≅ uliftDescent α ⋙ AddCommGrpCat.uliftFunctor.{s, t} :=
  NatIso.ofComponents (fun U ↦ (uliftDescentEquiv α hα U).toAddCommGrpIso) fun f ↦ by
    ext x
    exact ULift.down_injective (Subtype.ext (uliftDescentHom_naturality α f x))

/-- The isomorphism `uliftDescentIso α hα` followed by the universe lift of the inclusion is `α`. -/
lemma uliftDescentIso_hom_comp :
    (uliftDescentIso α hα).hom ≫
        Functor.whiskerRight (uliftDescentInclusion α)
          AddCommGrpCat.uliftFunctor.{s, t} = α := by
  ext U x
  exact ULift.down_injective rfl

/-- If `S` is a sheaf and `α` is injective on sections, then `uliftDescent α` is a sheaf. -/
lemma isSheaf_uliftDescent (J : GrothendieckTopology C) (hS : Presheaf.IsSheaf J S) :
    Presheaf.IsSheaf J (uliftDescent α) :=
  Presheaf.isSheaf_of_isSheaf_comp J _ AddCommGrpCat.uliftFunctor.{s, t}
    ((Presheaf.isSheaf_of_iso_iff (uliftDescentIso α hα)).1 hS)

end Presheaves

section Sheaves

variable (J : GrothendieckTopology C)

/-- The universe lift of abelian sheaves. It is an abbreviation, so that the lemmas and instances
for `sheafCompose` apply. -/
abbrev uliftSheafFunctor :
    Sheaf J AddCommGrpCat.{t} ⥤ Sheaf J AddCommGrpCat.{max t s} :=
  sheafCompose J AddCommGrpCat.uliftFunctor.{s, t}

/-- The universe lift of abelian sheaves is fully faithful. -/
def fullyFaithfulUliftSheafFunctor : (uliftSheafFunctor.{s, t} J).FullyFaithful :=
  fullyFaithfulSheafCompose J AddCommGrpCat.uliftFunctorFullyFaithful

/-- A monomorphism into the universe lift of an abelian sheaf is the universe lift of a monomorphism
of abelian sheaves. -/
theorem exists_uliftDescent {Y : Sheaf J AddCommGrpCat.{t}}
    {S : Sheaf J AddCommGrpCat.{max t s}} (i : S ⟶ (uliftSheafFunctor.{s} J).obj Y) [Mono i] :
    ∃ (S' : Sheaf J AddCommGrpCat.{t}) (i' : S' ⟶ Y) (_ : Mono i')
      (e : (uliftSheafFunctor.{s} J).obj S' ≅ S),
      e.hom ≫ i = (uliftSheafFunctor.{s} J).map i' := by
  have : Mono i.hom :=
    inferInstanceAs (Mono ((sheafToPresheaf J AddCommGrpCat.{max t s}).map i))
  have hα : ∀ U, Function.Injective (i.hom.app U) := fun U ↦
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  refine ⟨⟨uliftDescent i.hom, isSheaf_uliftDescent i.hom hα J S.property⟩,
    ObjectProperty.homMk (uliftDescentInclusion i.hom), ?_,
    ((fullyFaithfulSheafToPresheaf J AddCommGrpCat.{max t s}).preimageIso
      (uliftDescentIso i.hom hα).symm), ?_⟩
  · have hmono : Mono (uliftDescentInclusion i.hom) := by
      rw [NatTrans.mono_iff_mono_app]
      exact fun U ↦ (AddCommGrpCat.mono_iff_injective _).2
        (uliftDescentInclusion_injective i.hom U)
    exact (sheafToPresheaf J AddCommGrpCat.{t}).mono_of_mono_map hmono
  · exact Sheaf.hom_ext ((Iso.inv_comp_eq _).mpr (uliftDescentIso_hom_comp i.hom hα).symm)

variable [HasSheafify J AddCommGrpCat.{max t s}]
  [IsGrothendieckAbelian.{z} (Sheaf J AddCommGrpCat.{max t s})]
  {G : Sheaf J AddCommGrpCat.{t}}

/-- The universe lift of an injective abelian sheaf is injective if some universe lift is a
separator. -/
theorem injective_uliftSheafFunctor_obj
    (hG : IsSeparator ((uliftSheafFunctor.{s} J).obj G))
    (I : Sheaf J AddCommGrpCat.{t}) [Injective I] :
    Injective ((uliftSheafFunctor.{s} J).obj I) := by
  rw [injective_iff_rlp_monomorphisms_zero,
    ← IsGrothendieckAbelian.generatingMonomorphisms_rlp hG]
  rintro A B i ⟨T⟩
  obtain ⟨T', i', _, e, he⟩ := exists_uliftDescent J T.arrow
  have key : HasLiftingProperty ((uliftSheafFunctor.{s} J).map i')
      (0 : (uliftSheafFunctor.{s} J).obj I ⟶ 0) := by
    refine ⟨fun {f _} _ ↦ ⟨⟨{
      l := (uliftSheafFunctor.{s} J).map (Injective.factorThru
        ((fullyFaithfulUliftSheafFunctor.{s, t} J).preimage f) i')
      fac_left := ?_
      fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩⟩
    rw [← Functor.map_comp, Injective.comp_factorThru]
    exact (fullyFaithfulUliftSheafFunctor.{s, t} J).map_preimage f
  have e' : Arrow.mk ((uliftSheafFunctor.{s} J).map i') ≅ Arrow.mk (Subobject.arrow T) :=
    Arrow.isoMk e (Iso.refl _) (he.trans (Category.comp_id _).symm)
  exact (HasLiftingProperty.iff_of_arrow_iso_left e' _).1 key

/-- The universe lift of abelian sheaves preserves injective objects if some universe lift is a
separator. -/
theorem preservesInjectiveObjects_uliftSheafFunctor
    (hG : IsSeparator ((uliftSheafFunctor.{s} J).obj G)) :
    (uliftSheafFunctor.{s, t} J).PreservesInjectiveObjects where
  injective_obj {X} _ := injective_uliftSheafFunctor_obj J hG X

end Sheaves

end DCAG.Sheaves.UniverseLift
