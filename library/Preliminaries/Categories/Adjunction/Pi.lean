/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Right adjoints of the projections of a product decomposition

Let `L i : C ⥤ D i` be functors for which `C ⥤ ∏ i, D i` is an equivalence, where the categories
`D i` have zero objects.  Under this equivalence `L i` is a projection, and a right adjoint of `L i`
is the inclusion of a factor: its counit is an isomorphism, and its composition with `L l` is zero
for `l ≠ i`.

## Main results

* `CategoryTheory.Functor.isEquivalence_pi'_of_equiv`: reindexing.
* `CategoryTheory.Functor.isEquivalence_pi'_lift`: the equivalence restricts to full subcategories
  that correspond to each other.
* `CategoryTheory.Functor.isZero_of_forall_isZero_pi'`: an object whose images under all `L i` are
  zero is zero.
* `CategoryTheory.Adjunction.isIso_counit_app_of_isEquivalence_pi'`: the counit is an isomorphism.
* `CategoryTheory.Adjunction.isZero_obj_obj_of_isEquivalence_pi'`: the composition with another
  projection is zero.

## Tags

adjunction, product of categories, projection
-/

public section

universe w

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] {ι : Type w} {D : ι → Type*} [∀ i, Category* (D i)]
  (L : ∀ i, C ⥤ D i)

/-- If `C ⥤ ∏ k, D (e k)` is an equivalence for a bijection `e`, then so is `C ⥤ ∏ i, D i`. -/
theorem Functor.isEquivalence_pi'_of_equiv {κ : Type*} (e : κ ≃ ι)
    [h : (Functor.pi' fun k ↦ L (e k)).IsEquivalence] : (Functor.pi' L).IsEquivalence := by
  have : (Functor.pi' L ⋙ (Pi.equivalenceOfEquiv D e).inverse).IsEquivalence := h
  exact Functor.isEquivalence_of_comp_right _ (Pi.equivalenceOfEquiv D e).inverse

/-- Let `C ⥤ ∏ i, D i` be an equivalence, and let `P` and `Q i` be properties of the objects of `C`
and `D i` such that `X` has `P` if and only if every `L i X` has `Q i`.  Then the equivalence
restricts to the full subcategories. -/
theorem Functor.isEquivalence_pi'_lift [(Functor.pi' L).IsEquivalence] {P : ObjectProperty C}
    {Q : ∀ i, ObjectProperty (D i)} [∀ i, (Q i).IsClosedUnderIsomorphisms]
    (h : ∀ X, P X ↔ ∀ i, Q i ((L i).obj X)) :
    (Functor.pi' fun i ↦
      (Q i).lift (P.ι ⋙ L i) fun X ↦ (h X.obj).1 X.property i).IsEquivalence where
  faithful := ⟨fun {_ _ f g} hfg ↦ ObjectProperty.hom_ext _ ((Functor.pi' L).map_injective
    (funext fun i ↦ congrArg (Q i).ι.map (congrFun hfg i)))⟩
  full := ⟨fun {_ _} f ↦ ⟨ObjectProperty.homMk ((Functor.pi' L).preimage fun i ↦ (f i).hom),
    funext fun i ↦ ObjectProperty.hom_ext _
      (congrFun ((Functor.pi' L).map_preimage fun i ↦ (f i).hom) i)⟩⟩
  essSurj := ⟨fun Y ↦ by
    let e := (Functor.pi' L).objObjPreimageIso fun i ↦ (Y i).obj
    let X : P.FullSubcategory := ⟨(Functor.pi' L).objPreimage fun i ↦ (Y i).obj,
      (h _).2 fun i ↦ (Q i).prop_of_iso (Pi.isoApp e i).symm (Y i).property⟩
    exact ⟨X, ⟨Pi.isoMk fun i ↦ (Q i).isoMk (Pi.isoApp e i)⟩⟩⟩

/-- If `C ⥤ ∏ i, D i` is fully faithful, then an object of `C` whose images in all `D i` are zero is
zero. -/
theorem Functor.isZero_of_forall_isZero_pi' [(Functor.pi' L).Full] [(Functor.pi' L).Faithful]
    {X : C} (h : ∀ i, IsZero ((L i).obj X)) : IsZero X where
  unique_to Y := ⟨⟨⟨(Functor.pi' L).preimage fun i ↦ (h i).to_ ((L i).obj Y)⟩, fun _ ↦
    (Functor.pi' L).map_injective (funext fun i ↦ (h i).eq_of_src _ _)⟩⟩
  unique_from Y := ⟨⟨⟨(Functor.pi' L).preimage fun i ↦ (h i).from_ ((L i).obj Y)⟩, fun _ ↦
    (Functor.pi' L).map_injective (funext fun i ↦ (h i).eq_of_tgt _ _)⟩⟩

variable {L}

/-- Let `C ⥤ ∏ i, D i` be fully faithful and let `X` be an object of `C` whose images in `D l` are
zero for `l ≠ i`.  Then `C(Y, X) → D i (L i Y, L i X)` is bijective for every `Y`. -/
theorem Functor.map_bijective_of_forall_isZero_pi' [(Functor.pi' L).Full] [(Functor.pi' L).Faithful]
    {i : ι} {X : C} (h : ∀ l ≠ i, IsZero ((L l).obj X)) (Y : C) :
    Function.Bijective ((L i).map : (Y ⟶ X) → _) := by
  classical
  refine ⟨fun f g hfg ↦ (Functor.pi' L).map_injective (funext fun l ↦ ?_), fun g ↦ ?_⟩
  · by_cases hl : l = i
    · exact hl ▸ hfg
    · exact (h l hl).eq_of_tgt _ _
  · let m (l : ι) : (L l).obj Y ⟶ (L l).obj X :=
      if hl : l = i then hl ▸ g else (h l hl).from_ _
    obtain ⟨f, hf⟩ := (Functor.pi' L).map_surjective m
    exact ⟨f, (congrFun hf i).trans (dite_eq_left rfl)⟩

variable {i : ι} {R : D i ⥤ C} (adj : L i ⊣ R)

/-- Let `C ⥤ ∏ i, D i` be fully faithful and `L i ⊣ R`.  An object `X` of `C` with an isomorphism
`L i X ≅ A` whose images in `D l` are zero for `l ≠ i` is isomorphic to `R A`, by the morphism
adjoint to `L i X ≅ A`. -/
theorem Adjunction.isIso_homEquiv_of_forall_isZero_pi' [(Functor.pi' L).Full]
    [(Functor.pi' L).Faithful] {X : C} {A : D i} (e : (L i).obj X ≅ A)
    (h : ∀ l ≠ i, IsZero ((L l).obj X)) : IsIso (adj.homEquiv X A e.hom) := by
  refine isIso_of_yoneda_map_bijective _ fun Y ↦ ?_
  have h' : (fun f : Y ⟶ X ↦ f ≫ adj.homEquiv X A e.hom) =
      adj.homEquiv Y A ∘ (fun g : (L i).obj Y ⟶ (L i).obj X ↦ g ≫ e.hom) ∘ (L i).map :=
    funext fun f ↦ (adj.homEquiv_naturality_left f e.hom).symm
  rw [h']
  exact (adj.homEquiv Y A).bijective.comp
    (((Iso.homToEquiv e).bijective).comp (Functor.map_bijective_of_forall_isZero_pi' h Y))

variable [(Functor.pi' L).IsEquivalence] [∀ l, HasZeroObject (D l)]

variable (L) in
/-- If `C ⥤ ∏ i, D i` is an equivalence, then every object `A` of `D i` is the image of an object of
`C` whose images in `D l` are zero for `l ≠ i`. -/
theorem Functor.exists_iso_and_forall_isZero_pi' (A : D i) :
    ∃ X : C, Nonempty ((L i).obj X ≅ A) ∧ ∀ l ≠ i, IsZero ((L l).obj X) := by
  classical
  let B (l : ι) : D l := if hl : l = i then hl ▸ A else (HasZeroObject.zero' (D l)).zero
  let X := (Functor.pi' L).objPreimage B
  let e := (Functor.pi' L).objObjPreimageIso B
  refine ⟨X, ⟨Pi.isoApp e i ≪≫ eqToIso (dite_eq_left rfl)⟩, fun l hl ↦ ?_⟩
  refine IsZero.of_iso ?_ (Pi.isoApp e l)
  rw [show B l = _ from dite_eq_right hl]
  exact isZero_zero (D l)

/-- **The counit of the inclusion of a factor.**  If `C ⥤ ∏ i, D i` is an equivalence, then the
counit of an adjunction `L i ⊣ R` is an isomorphism. -/
theorem Adjunction.isIso_counit_app_of_isEquivalence_pi' (A : D i) : IsIso (adj.counit.app A) := by
  obtain ⟨X, ⟨e⟩, h⟩ := Functor.exists_iso_and_forall_isZero_pi' L A
  have := adj.isIso_homEquiv_of_forall_isZero_pi' e h
  have h' : (L i).map (adj.homEquiv X A e.hom) ≫ adj.counit.app A = e.hom :=
    (adj.homEquiv_counit (g := adj.homEquiv X A e.hom)).symm.trans (Equiv.symm_apply_apply _ _)
  have : IsIso ((L i).map (adj.homEquiv X A e.hom) ≫ adj.counit.app A) := by
    rw [h']
    infer_instance
  exact IsIso.of_isIso_comp_left ((L i).map (adj.homEquiv X A e.hom)) _

include adj in
/-- If `C ⥤ ∏ i, D i` is an equivalence and `L i ⊣ R`, then `L l (R A)` is zero for `l ≠ i`. -/
theorem Adjunction.isZero_obj_obj_of_isEquivalence_pi' {l : ι} (hl : l ≠ i) (A : D i) :
    IsZero ((L l).obj (R.obj A)) := by
  obtain ⟨X, ⟨e⟩, h⟩ := Functor.exists_iso_and_forall_isZero_pi' L A
  have := adj.isIso_homEquiv_of_forall_isZero_pi' e h
  exact (h l hl).of_iso ((L l).mapIso (asIso (adj.homEquiv X A e.hom))).symm

end CategoryTheory
