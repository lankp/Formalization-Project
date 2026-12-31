/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Descent.FlatBaseChange
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
import Preliminaries.Categories.MorphismProperty.NatIsoTransport
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
import SchemeTheory.ConstructionsOfSchemes.DerivedCoherent.ExactFunctor

/-!
# The bounded below derived category of a Serre subcategory

Let `P` be a Serre class of an abelian category `C`, with full subcategory `B`.  If every
monomorphism from an object of `B` stays a monomorphism after composition with a morphism to an
object of `B`, then $D^+(B) \to D^+_B(C)$ is an equivalence.  This is the dual of
[Stacks, Tag 0FCL].

## Main results

* `CategoryTheory.ObjectProperty.full_faithful_essImage_plus_mapDerivedCategory`: the functor
  $D^+(B) \to D(C)$ is fully faithful, and its essential image consists of the bounded below
  complexes with cohomology in `B`.
* `CategoryTheory.ObjectProperty.full_faithful_essImage_bounded_mapDerivedCategory`: the same for
  $D^b(B) \to D(C)$ and the bounded complexes.

## References

* [Stacks Project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)

## Tags

derived category, Serre subcategory, opposite category
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite

universe v u

namespace CategoryTheory.ObjectProperty

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

/-- The opposite of a Serre class is a Serre class of the opposite category. -/
instance isSerreClass_op : P.op.IsSerreClass where
  toIsClosedUnderSubobjects := ⟨fun f _ h ↦ P.prop_of_epi f.unop h⟩
  toIsClosedUnderQuotients := ⟨fun f _ h ↦ P.prop_of_mono f.unop h⟩
  toIsClosedUnderExtensions := ⟨fun hS h₁ h₃ ↦ P.prop_X₂_of_shortExact hS.unop h₃ h₁⟩

attribute [local instance] preservesFiniteLimits_ι_of_isWeakSerreClass
  preservesFiniteColimits_ι_of_isWeakSerreClass comp_preservesFiniteLimits
  comp_preservesFiniteColimits preservesFiniteLimits_op preservesFiniteColimits_op

private instance additive_opEquivalence_inverse : P.opEquivalence.inverse.Additive := ⟨rfl⟩

/-- The functor `D(B)ᵒᵖ ⥤ D(B')` for the full subcategories `B` of `P` and `B'` of the opposite
class. -/
private noncomputable def derivedOp :
    (DerivedCategory P.FullSubcategory)ᵒᵖ ⥤ DerivedCategory P.op.FullSubcategory :=
  (derivedOpEquivalence (C := P.FullSubcategory)).functor ⋙
    P.opEquivalence.inverse.mapDerivedCategory

private instance isEquivalence_derivedOp : P.derivedOp.IsEquivalence :=
  haveI : P.opEquivalence.symm.functor.Additive := additive_opEquivalence_inverse P
  haveI : P.opEquivalence.inverse.mapDerivedCategory.IsEquivalence :=
    (CategoryTheory.Equivalence.mapDerivedCategory
      P.opEquivalence.symm).isEquivalence_functor
  Functor.isEquivalence_trans _ _

/-- The functors induced by the two inclusions agree under the dualities. -/
private noncomputable def derivedOpCompIso :
    P.derivedOp ⋙ P.op.ι.mapDerivedCategory ≅
      P.ι.mapDerivedCategory.op ⋙ (derivedOpEquivalence (C := C)).functor :=
  Functor.isoWhiskerLeft (derivedOpEquivalence (C := P.FullSubcategory)).functor
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
        P.opEquivalence.inverse P.op.ι).symm ≪≫
    (P.ι.mapDerivedCategoryOpIso).symm

private theorem isLE_derivedOp_iff (X : DerivedCategory P.FullSubcategory) (n : ℤ) :
    (P.derivedOp.obj (op X)).IsLE (-n) ↔ X.IsGE n :=
  haveI : P.opEquivalence.symm.functor.Additive := additive_opEquivalence_inverse P
  (Functor.isLE_mapDerivedCategory_obj_iff P.opEquivalence.symm _ _).trans
    (isLE_derivedOpEquivalence_functor_obj_iff X n)

omit [Abelian C] [P.IsSerreClass] in
variable {P} in
/-- Suppose that for every monomorphism `X ⟶ Y` with `X` in `P` there is a morphism `Y ⟶ Y'` with
`Y'` in `P` and `X ⟶ Y'` a monomorphism. Then for every epimorphism `X ⟶ Y` in the opposite category
with `Y` in `P.op` there is a morphism `X' ⟶ X` with `X'` in `P.op` and `X' ⟶ Y` an epimorphism. -/
private theorem coversEpis_op
    (hP : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f → P X → ∃ (Y' : C) (g : Y ⟶ Y'), P Y' ∧ Mono (f ≫ g))
    ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y) (_ : Epi f) (hY : P.op Y) :
    ∃ (X' : Cᵒᵖ) (g : X' ⟶ X), P.op X' ∧ Epi (g ≫ f) := by
  obtain ⟨Z, g, hZ, hg⟩ := hP f.unop inferInstance hY
  exact ⟨op Z, g.op, hZ, inferInstanceAs (Epi (f.unop ≫ g).op)⟩

/-- If the functor of the opposite class is fully faithful on bounded above objects, then the
functor of `P` is bijective on morphisms between bounded below objects. -/
private theorem bijective_map_of_op [(Minus.ι ⋙ P.op.ι.mapDerivedCategory).Full]
    [(Minus.ι ⋙ P.op.ι.mapDerivedCategory).Faithful] (X Y : Plus P.FullSubcategory) :
    Function.Bijective (P.ι.mapDerivedCategory.map : (X.1 ⟶ Y.1) → _) := by
  have hm (X : Plus P.FullSubcategory) : ∃ n, (P.derivedOp.obj (op X.1)).IsLE n := by
    obtain ⟨n, hn⟩ := X.2
    exact ⟨-n, (P.isLE_derivedOp_iff _ n).2 hn⟩
  let X' : Minus P.op.FullSubcategory := ⟨_, hm X⟩
  let Y' : Minus P.op.FullSubcategory := ⟨_, hm Y⟩
  have h₁ : Function.Bijective (P.op.ι.mapDerivedCategory.map : (Y'.1 ⟶ X'.1) → _) :=
    (Function.Bijective.of_comp_iff _
      ((Functor.FullyFaithful.ofFullyFaithful Minus.ι).map_bijective Y' X')).1
      ((Functor.FullyFaithful.ofFullyFaithful
        (Minus.ι ⋙ P.op.ι.mapDerivedCategory)).map_bijective Y' X')
  have h₂ := h₁.comp
    ((Functor.FullyFaithful.ofFullyFaithful P.derivedOp).map_bijective (op Y.1) (op X.1))
  let D := (derivedOpEquivalence (C := C)).functor
  refine ⟨fun f g h ↦ Quiver.Hom.op_inj (h₂.1 ?_), fun g ↦ ?_⟩
  · refine (cancel_mono (P.derivedOpCompIso.hom.app _)).1 ?_
    exact (P.derivedOpCompIso.hom.naturality f.op).trans <|
      (congrArg (fun k ↦ P.derivedOpCompIso.hom.app _ ≫ D.map (Quiver.Hom.op k)) h).trans
        (P.derivedOpCompIso.hom.naturality g.op).symm
  · obtain ⟨f, hf⟩ := h₂.2
      (P.derivedOpCompIso.hom.app (op Y.1) ≫ D.map g.op ≫ P.derivedOpCompIso.inv.app (op X.1))
    refine ⟨f.unop, Quiver.Hom.op_inj (D.map_injective ?_)⟩
    refine (cancel_epi (P.derivedOpCompIso.hom.app (op Y.1))).1 ?_
    refine (P.derivedOpCompIso.hom.naturality f).symm.trans ?_
    exact (congrArg (· ≫ P.derivedOpCompIso.hom.app (op X.1)) hf).trans (by simp [D])

private theorem essImage_plus_iff_op (X : DerivedCategory C) :
    (Plus.ι ⋙ P.ι.mapDerivedCategory).essImage X ↔
      (Minus.ι ⋙ P.op.ι.mapDerivedCategory).essImage
        ((derivedOpEquivalence (C := C)).functor.obj (op X)) := by
  let D := (derivedOpEquivalence (C := C)).functor
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    obtain ⟨n, hn⟩ := Y.2
    exact ⟨⟨_, -n, (P.isLE_derivedOp_iff _ n).2 hn⟩,
      ⟨P.derivedOpCompIso.app (op Y.1) ≪≫ D.mapIso e.symm.op⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    obtain ⟨n, hn⟩ := Y.2
    let Z := P.derivedOp.objPreimage Y.1
    let i : P.derivedOp.obj Z ≅ Y.1 := P.derivedOp.objObjPreimageIso Y.1
    have hZ : Z.unop.IsGE (-n) := (P.isLE_derivedOp_iff Z.unop (-n)).1 <| by
      rw [neg_neg]
      exact TStructure.t.isLE_of_iso i.symm n
    exact ⟨⟨Z.unop, -n, hZ⟩, ⟨(D.preimageIso ((P.derivedOpCompIso.app Z).symm ≪≫
      P.op.ι.mapDerivedCategory.mapIso i ≪≫ e)).unop.symm⟩⟩

variable {P} in
/-- Let `P` be a Serre class of an abelian category `C`, with full subcategory `B`, such that for
every monomorphism `f : X ⟶ Y` of `C` with `X` in `B` there is a morphism `g : Y ⟶ Y'` with `Y'` in
`B` and `f ≫ g` a monomorphism.  Then `D⁺(B) ⥤ D(C)` is fully faithful, and its essential image
consists of the bounded below objects with cohomology in `B`.  This is the dual of
[Stacks, Tag 0FCL]. -/
theorem full_faithful_essImage_plus_mapDerivedCategory
    (hP : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f → P X → ∃ (Y' : C) (g : Y ⟶ Y'), P Y' ∧ Mono (f ≫ g)) :
    (Plus.ι ⋙ P.ι.mapDerivedCategory).Full ∧ (Plus.ι ⋙ P.ι.mapDerivedCategory).Faithful ∧
      ∀ X : DerivedCategory C, (Plus.ι ⋙ P.ι.mapDerivedCategory).essImage X ↔
        (∃ n : ℤ, X.IsGE n) ∧ ∀ i : ℤ, P ((homologyFunctor C i).obj X) := by
  obtain ⟨h₁, h₂, h₃⟩ := P.op.full_faithful_essImage_minus_mapDerivedCategory (coversEpis_op hP)
  refine ⟨⟨fun {X Y} f ↦ ?_⟩, ⟨fun {X Y} f g h ↦ ?_⟩, fun X ↦ ?_⟩
  · obtain ⟨g, hg⟩ := (P.bijective_map_of_op X Y).2 f
    exact ⟨⟨g⟩, hg⟩
  · exact Plus.ι.map_injective ((P.bijective_map_of_op X Y).1 h)
  · rw [essImage_plus_iff_op, h₃]
    refine and_congr ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩⟩
      ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · exact (isLE_derivedOpEquivalence_functor_obj_iff X (-n)).1 (by simpa using hn)
    · exact (isLE_derivedOpEquivalence_functor_obj_iff X n).2 hn
    · exact P.op.prop_of_iso (derivedHomologyOpObjIso (-i) i (by lia) X) (h (-i))
    · exact P.op.prop_of_iso (derivedHomologyOpObjIso i (-i) (by lia) X).symm (h (-i))

variable {P} in
/-- Let `P` be a Serre class of an abelian category `C`, with full subcategory `B`, such that for
every monomorphism `f : X ⟶ Y` of `C` with `X` in `B` there is a morphism `g : Y ⟶ Y'` with `Y'` in
`B` and `f ≫ g` a monomorphism.  Then `Dᵇ(B) ⥤ D(C)` is fully faithful, and its essential image
consists of the bounded objects with cohomology in `B`. -/
theorem full_faithful_essImage_bounded_mapDerivedCategory
    (hP : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f → P X → ∃ (Y' : C) (g : Y ⟶ Y'), P Y' ∧ Mono (f ≫ g)) :
    (Bounded.ι ⋙ P.ι.mapDerivedCategory).Full ∧ (Bounded.ι ⋙ P.ι.mapDerivedCategory).Faithful ∧
      ∀ X : DerivedCategory C, (Bounded.ι ⋙ P.ι.mapDerivedCategory).essImage X ↔
        TStructure.t.bounded X ∧ ∀ i : ℤ, P ((homologyFunctor C i).obj X) := by
  obtain ⟨h₁, h₂, h₃⟩ := full_faithful_essImage_plus_mapDerivedCategory hP
  let j (X : Bounded P.FullSubcategory) : Plus P.FullSubcategory := ⟨X.1, X.2.1⟩
  refine ⟨⟨fun {X Y} f ↦ ?_⟩, ⟨fun {X Y} f g h ↦ ?_⟩, fun X ↦ ⟨?_, fun ⟨h, h'⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := (Plus.ι ⋙ P.ι.mapDerivedCategory).map_surjective (X := j X) (Y := j Y) f
    exact ⟨⟨g.hom⟩, hg⟩
  · exact Bounded.ι.map_injective <| congrArg (fun k ↦ k.hom) <|
      (Plus.ι ⋙ P.ι.mapDerivedCategory).map_injective (X := j X) (Y := j Y)
        (a₁ := ⟨f.hom⟩) (a₂ := ⟨g.hom⟩) h
  · rintro ⟨Y, ⟨e⟩⟩
    have hX := (h₃ X).1 ⟨j Y, ⟨e⟩⟩
    refine ⟨⟨hX.1, ?_⟩, hX.2⟩
    obtain ⟨n, hn⟩ := (DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).1
      ((DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff P.ι Y.1).2
        ((DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).2 Y.2.2))
    exact ⟨n, TStructure.t.isLE_of_iso (X := P.ι.mapDerivedCategory.obj Y.1) e n⟩
  · obtain ⟨Y, ⟨e⟩⟩ := (h₃ X).2 ⟨h.1, h'⟩
    obtain ⟨n, hn⟩ := h.2
    refine ⟨⟨Y.1, Y.2, ?_⟩, ⟨e⟩⟩
    exact (DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).1
      ((DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff P.ι Y.1).1
        ((DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).2
          ⟨n, TStructure.t.isLE_of_iso e.symm n⟩))

end CategoryTheory.ObjectProperty
