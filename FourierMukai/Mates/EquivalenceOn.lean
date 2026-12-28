/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.Components
public import FourierMukai.Mates.MateRestrict
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import FourierMukai.CategoricalPreliminaries.EquivalenceOn

/-!
# Mates of adjunctions that restrict to equivalent subcategories

Let `G : A ⥤ C` be a functor that restricts to an equivalence between full subcategories `PA` of
`A` and `PC` of `C`. On `PA` it reflects isomorphisms and zero objects, and it restricts to an
equivalence between subcategories of `PA` and `PC` that correspond to each other. If two adjunctions
`L₁ ⊣ R₁` and `L₂ ⊣ R₂` restrict to subcategories on which `G` and `H` are equivalences, then the
mate of an isomorphism `G ⋙ L₂ ≅ L₁ ⋙ H` is an isomorphism on these subcategories, and the units of
the two adjunctions are isomorphisms at the same objects.

## Main results

* `FourierMukai.Mates.isEquivalenceOn_of_le`: the restriction of an equivalence.
* `FourierMukai.Mates.isIso_map_iff_of_isEquivalenceOn`,
  `FourierMukai.Mates.isZero_obj_iff_of_isEquivalenceOn`: isomorphisms and zero objects.
* `FourierMukai.Mates.isIso_mate_app_of_isEquivalenceOn`: the mate of an isomorphism.
* `FourierMukai.Mates.isIso_unit_app_iff_of_isEquivalenceOn`: the units.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.3.

## Tags

mate, adjunction, equivalence
-/

public section

open CategoryTheory CategoryTheory.Limits
open FourierMukai.CategoricalPreliminaries FourierMukai.Equivalence

namespace FourierMukai.Mates

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {PA : ObjectProperty A} {PB : ObjectProperty B} {PC : ObjectProperty C} {PD : ObjectProperty D}

/-- If `F` restricts to an equivalence `P → Q`, and `P' ≤ P` and `Q' ≤ Q` correspond to each other
under `F`, then `F` restricts to an equivalence `P' → Q'`. -/
theorem isEquivalenceOn_of_le
    {P P' : ObjectProperty A} {Q Q' : ObjectProperty C} [Q'.IsClosedUnderIsomorphisms] {F : A ⥤ C}
    (h : IsEquivalenceOn P Q F) (hP : P' ≤ P) (hQ : Q' ≤ Q)
    (hF : ∀ X, P X → (P' X ↔ Q' (F.obj X))) :
    IsEquivalenceOn P' Q' F := by
  refine isEquivalenceOn_of_fullyFaithfulOn
    (h.fullyFaithfulOn.mono hP fun X hX ↦ (hF X (hP X hX)).1 hX) fun Y hY ↦ ?_
  obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_iso (hQ Y hY)
  exact ⟨X, (hF X hX).2 (Q'.prop_of_iso e hY), ⟨e⟩⟩

/-- A functor that is an equivalence `PA → PC` reflects isomorphisms between objects of `PA`. -/
theorem isIso_map_iff_of_isEquivalenceOn {G : A ⥤ C} (hG : IsEquivalenceOn PA PC G)
    {X Y : A} (hX : PA X) (hY : PA Y) (φ : X ⟶ Y) : IsIso (G.map φ) ↔ IsIso φ := by
  obtain ⟨h, _⟩ := hG
  let ψ : (⟨X, hX⟩ : PA.FullSubcategory) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk φ
  rw [show φ = ψ.hom from rfl, ObjectProperty.isIso_hom_iff,
    ← isIso_iff_of_reflects_iso ψ (resFunctor (PA := PA) (PB := PC) G h),
    ← ObjectProperty.isIso_hom_iff]
  rfl

/-- An object is zero if and only if it has only one endomorphism. -/
private theorem isZero_iff_subsingleton_end [HasZeroMorphisms A] (X : A) :
    IsZero X ↔ Subsingleton (X ⟶ X) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h.eq_of_src _ _⟩, fun _ ↦ (IsZero.iff_id_eq_zero X).2 (Subsingleton.elim _ _)⟩

/-- A functor that is bijective on the endomorphisms of `X` maps `X` to a zero object if and only if
`X` is zero. -/
theorem isZero_obj_iff_of_bijective_map [HasZeroMorphisms A] [HasZeroMorphisms C]
    {G : A ⥤ C} {X : A} (hG : Function.Bijective fun f : X ⟶ X ↦ G.map f) :
    IsZero (G.obj X) ↔ IsZero X := by
  rw [isZero_iff_subsingleton_end, isZero_iff_subsingleton_end]
  exact (Equiv.ofBijective _ hG).subsingleton_congr.symm

/-- A functor that is an equivalence `PA → PC` reflects zero objects among the objects of `PA`. -/
theorem isZero_obj_iff_of_isEquivalenceOn [HasZeroMorphisms A] [HasZeroMorphisms C]
    {G : A ⥤ C} (hG : IsEquivalenceOn PA PC G) {X : A} (hX : PA X) :
    IsZero (G.obj X) ↔ IsZero X :=
  isZero_obj_iff_of_bijective_map (hG.fullyFaithfulOn.map_bijective hX hX)

/-- If `F` restricts to equivalences `P → Q` and `P' → Q'` with `P' ≤ P`, then an object of `P` lies
in `P'` if and only if its image lies in `Q'`. -/
theorem prop_iff_of_isEquivalenceOn {P P' : ObjectProperty A} {Q Q' : ObjectProperty C}
    [P'.IsClosedUnderIsomorphisms] {F : A ⥤ C} (h : IsEquivalenceOn P Q F)
    (h' : IsEquivalenceOn P' Q' F) (hP : P' ≤ P) {X : A} (hX : P X) : P' X ↔ Q' (F.obj X) := by
  refine ⟨h'.choose X, fun hQ ↦ ?_⟩
  obtain ⟨X', hX', ⟨e⟩⟩ := h'.exists_iso hQ
  obtain ⟨φ, hφ⟩ := (h.fullyFaithfulOn.map_bijective hX (hP _ hX')).2 e.hom
  have : IsIso φ := (isIso_map_iff_of_isEquivalenceOn h hX (hP _ hX') φ).1 (hφ ▸ inferInstance)
  exact P'.prop_of_iso (asIso φ).symm hX'

variable {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) [IsIso α]
  (hG : IsEquivalenceOn PA PC G) (hH : IsEquivalenceOn PB PD H)
  (hL₁ : ∀ X, PA X → PB (L₁.obj X)) (hR₁ : ∀ X, PB X → PA (R₁.obj X))
  (hL₂ : ∀ X, PC X → PD (L₂.obj X)) (hR₂ : ∀ X, PD X → PC (R₂.obj X))

include hG hH hL₁ hR₁ hL₂ hR₂ in
/-- If two adjunctions restrict to full subcategories on which `G` and `H` are equivalences, then
the mate of an isomorphism `α : G ⋙ L₂ ⟶ L₁ ⋙ H` is an isomorphism at the objects of the
subcategory: it is there the mate of the restriction of `α` (Lemma 2.3 (4)). -/
theorem isIso_mate_app_of_isEquivalenceOn (X : B) (hX : PB X) :
    IsIso ((mate adj₁ adj₂ α).app X) := by
  obtain ⟨hG, _⟩ := hG
  obtain ⟨hH, _⟩ := hH
  have : IsIso (resTwoCell α hG hL₂ hL₁ hH) :=
    (isIso_resTwoCell_iff α hG hL₂ hL₁ hH).2 fun _ _ ↦ inferInstance
  have h := isIso_mate_of_isEquivalence (resAdj adj₁ hL₁ hR₁) (resAdj adj₂ hL₂ hR₂)
    (resTwoCell α hG hL₂ hL₁ hH)
  rw [show mate (resAdj adj₁ hL₁ hR₁) (resAdj adj₂ hL₂ hR₂) (resTwoCell α hG hL₂ hL₁ hH) = _ from
    mateEquiv_resTwoCell adj₁ adj₂ α hG hH hL₁ hR₁ hL₂ hR₂] at h
  exact (isIso_resTwoCell_iff _ hR₁ hG hH hR₂).1 h X hX

include α hG hH hL₁ hR₁ hL₂ hR₂ in
/-- In the situation of `isIso_mate_app_of_isEquivalenceOn`, the unit of `L₁ ⊣ R₁` is an isomorphism
at `X` if and only if the unit of `L₂ ⊣ R₂` is one at `G(X)`. -/
theorem isIso_unit_app_iff_of_isEquivalenceOn (X : A) (hX : PA X) :
    IsIso (adj₁.unit.app X) ↔ IsIso (adj₂.unit.app (G.obj X)) := by
  have := isIso_mate_app_of_isEquivalenceOn adj₁ adj₂ α hG hH hL₁ hR₁ hL₂ hR₂ _ (hL₁ X hX)
  rw [← isIso_map_iff_of_isEquivalenceOn hG hX (hR₁ _ (hL₁ X hX)),
    ← isIso_comp_right_iff _ ((mate adj₁ adj₂ α).app (L₁.obj X)),
    map_unit_comp_mate_app adj₁ adj₂ α X, isIso_comp_right_iff]

end FourierMukai.Mates
