/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Monomorphisms of presheaves relatively representable by a property

A monomorphism of presheaves `F ⟶ G` is relatively representable by morphisms with a property `P`
when, for every representable presheaf `h_T` over `G`, the locus in `T` where `h_T ⟶ G` factors
through `F` is given by a morphism with property `P`.

## Main results

* `CategoryTheory.MorphismProperty.presheaf_of_forall_exists_comp_eq_iff`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.MorphismProperty

/-- A morphism of presheaves which is a monomorphism satisfies a property `P` relative to the Yoneda
embedding as soon as, for every `p : h_T ⟶ G`, the morphisms `T' ⟶ T` whose composite with `p`
factors through it are those which factor through a morphism with property `P`. -/
theorem presheaf_of_forall_exists_comp_eq_iff {C : Type u}
    [Category.{v} C] {P : MorphismProperty C} [P.RespectsIso] {F G : Cᵒᵖ ⥤ Type v} (j : F ⟶ G)
    [Mono j]
    (h : ∀ ⦃T : C⦄ (p : yoneda.obj T ⟶ G), ∃ (V : C) (s : V ⟶ T), P s ∧ Mono s ∧
      ∀ (T' : C) (k : T' ⟶ T),
        (∃ a : yoneda.obj T' ⟶ F, a ≫ j = yoneda.map k ≫ p) ↔ ∃ t : T' ⟶ V, t ≫ s = k) :
    P.presheaf j := by
  refine MorphismProperty.relative.of_exists fun T p ↦ ?_
  obtain ⟨V, s, hs, _, hV⟩ := h p
  obtain ⟨a, ha⟩ := (hV V s).2 ⟨𝟙 V, Category.id_comp s⟩
  refine ⟨V, a, s, IsPullback.of_forall_isPullback_app fun T' ↦ ?_, hs⟩
  have hj : Function.Injective (j.app T') := (mono_iff_injective _).1 inferInstance
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy ↦ ?_, fun x k hxk ↦ ?_⟩
  · simpa using congr_app ha T'
  · exact (cancel_mono s).1 hxy.2
  · have hk : yonedaEquiv (yoneda.map (show T'.unop ⟶ T from k) ≫ p) = p.app T' k := by
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    obtain ⟨t, ht⟩ := (hV T'.unop k).1 ⟨yonedaEquiv.symm x, yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hxk.trans hk.symm)⟩
    refine ⟨t, hj ?_, ht⟩
    have h1 := ConcreteCategory.congr_hom (congr_app ha T') t
    refine Eq.trans h1 (Eq.trans ?_ hxk.symm)
    exact congrArg (p.app T') ht

end CategoryTheory.MorphismProperty
