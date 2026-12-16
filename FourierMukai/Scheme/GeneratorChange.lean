/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Scheme.PreferredClass
import FourierMukai.WeakApproximability.AisleLiftVanishing
import FourierMukai.WeakApproximability.Closure
import FourierMukai.WeakApproximability.CompactAb
import FourierMukai.WeakApproximability.GluedNormalization
import FourierMukai.WeakApproximability.GluingZeroDetecting
import FourierMukai.WeakApproximability.Shift
import FourierMukai.WeakApproximability.ZeroDetectingGenerator

/-!
# Changing the generator of weak-approximation data

In a pretriangulated category, the objects lying in some symmetric coproduct envelope
`⟨H⟩^[-n,n]` form a triangulated subcategory, and so do the objects whose Homs into the aisles
of a `t`-structure vanish from some point on.  Consequently weak-approximation data with
generator `G` give weak-approximation data with any generator `H` whose thick envelope contains
`G` and which lies in a bounded envelope of `G` (`exists_changeGenerator`).

## Main definitions

* `RelativeFM.OpenClosedCompletionW3.BoundedEnvelope`: the objects of some `⟨H⟩^[-n,n]`.
* `RelativeFM.OpenClosedCompletionW3.HomVanishesBelow`: the objects with eventually vanishing
  Homs into the aisles of a `t`-structure.

## Main results

* `RelativeFM.OpenClosedCompletionW3.exists_changeGenerator`: change of generator.

## Implementation notes

The namespace is that of the older layer `FourierMukai/Scheme/`.  The target of this module is
`FourierMukai/WeakApproximability/GeneratorChange.lean`, where the names follow the naming rules
(`artifacts/scheme-usage/targets.tsv`).
-/

@[expose] public section

namespace RelativeFM.OpenClosedCompletionW3

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeFM RelativeWeakApprox RelativeWeakApprox.PaperM2
open RelativeFM.NeemanPreferredM6
open ZeroObject

universe v u uZ uD uU

section Abstract

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### The bounded coproduct envelope `⋃ₙ ⟨H⟩^[-n,n]` -/

/-- Objects lying in some symmetric coproduct envelope `⟨H⟩^[-n,n]`. -/
def BoundedEnvelope (H : C) : ObjectProperty C := fun X =>
  ∃ n : ℤ, 0 ≤ n ∧ envelope H (-n) n X

lemma self_mem_envelope_zero (H : C) : envelope H 0 0 H :=
  shiftInterval_le_envelope H 0 0 H
    ⟨0, le_rfl, le_rfl, ⟨by simpa using (shiftFunctorZero C ℤ).symm.app H⟩⟩

lemma zero_mem_envelope_zero (H : C) : envelope H 0 0 (0 : C) := by
  refine ⟨H⟦-(0 : ℤ)⟧,
    Coprod.of_mem _ ⟨0, le_rfl, le_rfl, ⟨Iso.refl _⟩⟩, ⟨?_⟩⟩
  exact ⟨0, 0, (isZero_zero C).eq_of_src _ _⟩

instance (H : C) : (BoundedEnvelope H).ContainsZero :=
  ⟨⟨0, isZero_zero C, 0, le_rfl, zero_mem_envelope_zero H⟩⟩

instance (H : C) : (BoundedEnvelope H).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ObjectProperty.IsStableUnderShiftBy.mk <| by
    intro X hX
    obtain ⟨n, hn, hX⟩ := hX
    rw [ObjectProperty.prop_shift_iff]
    refine ⟨n + |a|, by positivity, ?_⟩
    have h := map_shift_envelope H (-n) n a hX
    exact envelope_mono H (by have := le_abs_self a; omega)
      (by have := neg_abs_le a; omega) _ h

instance (H : C) : (BoundedEnvelope H).IsStableUnderRetracts where
  of_retract := by
    intro X Y r hY
    obtain ⟨n, hn, hY⟩ := hY
    have := envelope_isStableUnderRetracts H (-n) n
    exact ⟨n, hn, ObjectProperty.prop_of_retract _ r hY⟩

instance (H : C) : (BoundedEnvelope H).IsTriangulatedClosed₂ := by
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  obtain ⟨n₁, hn₁, h₁⟩ := h₁
  obtain ⟨n₃, hn₃, h₃⟩ := h₃
  let n := max n₁ n₃
  have := envelope_isTriangulatedClosed₂ H (-n) n
  refine ⟨n, le_trans hn₁ (le_max_left _ _), ?_⟩
  exact ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT
    (envelope_mono H (by have := le_max_left n₁ n₃; omega) (le_max_left _ _) _ h₁)
    (envelope_mono H (by have := le_max_right n₁ n₃; omega) (le_max_right _ _) _ h₃)

instance (H : C) : (BoundedEnvelope H).IsTriangulated where

/-- The finite thick envelope of `H` lies in a bounded coproduct envelope. -/
theorem triangEnvelope_le_boundedEnvelope (H : C) :
    (ObjectProperty.singleton H).triangEnvelope ≤ BoundedEnvelope H := by
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  exact ⟨0, le_rfl, by simpa using self_mem_envelope_zero H⟩

/-- If `G ∈ ⟨H⟩^[-n,n]`, then `⟨G⟩^[a,b] ⊆ ⟨H⟩^[a-n,b+n]`.  This is the
minimality of LP26 Lemma 3.1(1) together with the shift formula 3.1(2). -/
theorem envelope_le_envelope_of_mem [HasCoproducts.{v} C] {G H : C} {n : ℤ}
    (hG : envelope H (-n) n G) (a b : ℤ) :
    envelope G a b ≤ envelope H (a - n) (b + n) := by
  have : ∀ J : Type v, (envelope H (a - n) (b + n)).IsClosedUnderColimitsOfShape
      (Discrete J) := fun J => envelope_isClosedUnderColimitsOfShape_discrete H (a - n) (b + n) J
  have := envelope_isTriangulatedClosed₂ H (a - n) (b + n)
  have := envelope_isStableUnderRetracts H (a - n) (b + n)
  apply envelope_le_of_shiftInterval_le
  rintro X ⟨k, hak, hkb, ⟨e⟩⟩
  have h := map_shift_envelope H (-n) n (-k) hG
  exact (envelope H (a - n) (b + n)).prop_of_iso e.symm
    (envelope_mono H (by omega) (by omega) _ h)

/-! ### Eventual Hom vanishing into a `t`-structure -/

/-- Objects all of whose maps into `t^{≤ -N}` vanish, for some `N`. -/
def HomVanishesBelow (t : TStructure C) : ObjectProperty C := fun X =>
  ∃ N : ℤ, ∀ ⦃Y : C⦄, t.le (-N) Y → ∀ f : X ⟶ Y, f = 0

instance (t : TStructure C) : (HomVanishesBelow t).ContainsZero :=
  ⟨⟨0, isZero_zero C, 0, fun _ _ _ => (isZero_zero C).eq_of_src _ _⟩⟩

instance (t : TStructure C) : (HomVanishesBelow t).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ObjectProperty.IsStableUnderShiftBy.mk <| by
    intro X hX
    obtain ⟨N, hN⟩ := hX
    rw [ObjectProperty.prop_shift_iff]
    refine ⟨N + |a|, fun Y hY f => ?_⟩
    have hY' : t.le (-N) (Y⟦-a⟧) := by
      have h := t.le_shift (-(N + |a|)) (-a) (-(N + |a|) + a) (by ring) Y hY
      exact t.le_monotone (by have := le_abs_self a; omega) _ h
    have h0 := hN hY' ((shiftShiftNeg X a).inv ≫ f⟦-a⟧')
    have h1 : f⟦-a⟧' = 0 := by
      rw [← cancel_epi (shiftShiftNeg X a).inv, comp_zero]
      exact h0
    apply (shiftFunctor C (-a)).map_injective
    rw [h1, Functor.map_zero]

instance (t : TStructure C) : (HomVanishesBelow t).IsStableUnderRetracts where
  of_retract := by
    intro X Y r hY
    obtain ⟨N, hN⟩ := hY
    refine ⟨N, fun Z hZ f => ?_⟩
    calc f = (r.i ≫ r.r) ≫ f := by rw [r.retract, Category.id_comp]
      _ = r.i ≫ (r.r ≫ f) := Category.assoc _ _ _
      _ = 0 := by rw [hN hZ (r.r ≫ f), comp_zero]

instance (t : TStructure C) : (HomVanishesBelow t).IsTriangulatedClosed₂ := by
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₃, hN₃⟩ := h₃
  refine ⟨max N₁ N₃, fun Y hY f => ?_⟩
  have hY₁ : t.le (-N₁) Y := t.le_monotone (by have := le_max_left N₁ N₃; omega) _ hY
  have hY₃ : t.le (-N₃) Y := t.le_monotone (by have := le_max_right N₁ N₃; omega) _ hY
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f (hN₁ hY₁ _)
  rw [hg, hN₃ hY₃ g, comp_zero]

instance (t : TStructure C) : (HomVanishesBelow t).IsTriangulated where

/-- Eventual vanishing into `t^{≤ -N}` propagates along a finite thick
envelope. -/
theorem triangEnvelope_le_homVanishesBelow (t : TStructure C) {G : C}
    (hG : HomVanishesBelow t G) :
    (ObjectProperty.singleton G).triangEnvelope ≤ HomVanishesBelow t := by
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  exact hG

/-! ### Change of generator -/

/-- **Generator independence of weak approximability.**  Weak approximation
data `W` with generator `G` produce weak approximation data with the same
`t`-structure and generator any compact zero-detecting `H` for which `G` and
`H` lie in each other's finite thick envelopes.  No input is used. -/
theorem exists_changeGenerator
    [CategoryTheory.IsTriangulated C] [HasCoproducts.{v} C]
    (W : PaperWeakApproximationData C) {H : C}
    (hHc : IsCompactAb H) (hHg : IsPaperGenerator H)
    (hGH : (ObjectProperty.singleton H).triangEnvelope W.G)
    (hHG : (ObjectProperty.singleton W.G).triangEnvelope H) :
    ∃ W' : PaperWeakApproximationData C, W'.G = H ∧ W'.t = W.t := by
  obtain ⟨n, hn, hGn⟩ := triangEnvelope_le_boundedEnvelope H W.G hGH
  have hGminus : W.t.minus W.G := ⟨W.A, ⟨W.G_mem_le⟩⟩
  obtain ⟨a, ha⟩ := (((ObjectProperty.singleton W.G).triangEnvelope_le_iff
    (Q := W.t.minus)).mpr (ObjectProperty.singleton_le_iff.mpr hGminus)) H hHG
  have hGvan : HomVanishesBelow W.t W.G := ⟨W.A, fun _ hY f => W.hom_vanishing hY f⟩
  obtain ⟨N, hN⟩ := triangEnvelope_le_homVanishesBelow W.t hGvan H hHG
  let A' : ℤ := max (max (W.A + n) a) (max N 1)
  have hA₁ : W.A + n ≤ A' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA₂ : a ≤ A' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA₃ : N ≤ A' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA₄ : 1 ≤ A' := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨
    { G := H
      t := W.t
      A := A'
      isWeakApproximationData.A_pos := by omega
      isWeakApproximationData.G_compact := hHc
      isWeakApproximationData.G_paperGenerates := hHg
      isWeakApproximationData.G_mem_le := W.t.le_monotone hA₂ _ ha.le
      isWeakApproximationData.hom_vanishing :=
        fun {Y} hY f => hN (W.t.le_monotone (by omega) Y hY) f
      isWeakApproximationData.exists_triangle := by
        intro F hF
        obtain ⟨E, D, f, g, h, hT, hE, hD⟩ := W.exists_triangle F hF
        refine ⟨E, D, f, g, h, hT, ?_, hD⟩
        have hE' := envelope_le_envelope_of_mem hGn (-W.A) W.A E hE
        exact envelope_mono H (by omega) (by omega) E hE' }, rfl, rfl⟩

end Abstract

end

end RelativeFM.OpenClosedCompletionW3

#print axioms RelativeFM.OpenClosedCompletionW3.envelope_le_envelope_of_mem
#print axioms RelativeFM.OpenClosedCompletionW3.triangEnvelope_le_boundedEnvelope
#print axioms RelativeFM.OpenClosedCompletionW3.triangEnvelope_le_homVanishesBelow
#print axioms RelativeFM.OpenClosedCompletionW3.exists_changeGenerator
