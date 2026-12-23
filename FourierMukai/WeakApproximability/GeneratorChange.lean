/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.PreferredEquivalence.PreferredClass
import FourierMukai.WeakApproximability.AisleLiftVanishing
import FourierMukai.WeakApproximability.Closure
import FourierMukai.WeakApproximability.CompactAb
import FourierMukai.WeakApproximability.GluedNormalization
import FourierMukai.WeakApproximability.GluingZeroDetecting
import FourierMukai.WeakApproximability.Shift
import FourierMukai.WeakApproximability.TStructureEquivalence
import FourierMukai.WeakApproximability.ZeroDetectingGenerator

/-!
# Changing the generator and the `t`-structure of weak-approximation data

In a pretriangulated category, the objects lying in some symmetric coproduct envelope
`⟨H⟩^[-n,n]` form a triangulated subcategory, and so do the objects whose Homs into the aisles
of a `t`-structure vanish from some point on.  Consequently weak-approximation data with
generator `G` give weak-approximation data with any generator `H` whose thick envelope contains
`G` and which lies in a bounded envelope of `G` (`exists_changeGenerator`).  When every compact
zero-detecting object classically generates the compact objects (Stacks 09SR), the thick
envelopes are automatic, and data at a `t`-structure in Neeman's preferred class move to any
compactly generated `t`-structure with any compact zero-detecting generator
(`exists_paperData_at_generated`).

This gives the open/closed step of LP26 Theorem 1.1 (`thm:glueing_weak_approx`) at arbitrary
endpoint data: an `OpenClosedFrame` is the data of LP26 Lemma 4.3 (`lem:normalize`) and
Setup 4.4 (`setup:standing`) without any approximation package, and
`OpenClosedFrame.exists_paperData` glues approximation data given at any generators and any
`t`-structures in the preferred class into data at any preferred middle `t`-structure.

## Main definitions

* `RelativeWeakApprox.BoundedEnvelope`: the objects of some `⟨H⟩^[-n,n]`.
* `RelativeWeakApprox.HomVanishesBelow`: the objects with eventually vanishing Homs into the
  aisles of a `t`-structure.
* `RelativeWeakApprox.CompactGeneratorsClassicallyGenerate`: Stacks 09SR, direction
  (2) ⇒ (1), for a single generator, with `IsCompactAb` for compactness.
* `RelativeWeakApprox.OpenClosedFrame`: the data of LP26 Lemma 4.3 and Setup 4.4 without
  approximation packages.

## Main results

* `RelativeWeakApprox.exists_changeGenerator`: change of generator.
* `RelativeWeakApprox.tStructureEquivalent_of_inPreferredClass`: Neeman's Corollary 2.8,
  preferred-class form.
* `RelativeWeakApprox.exists_paperData_at_generated`: change of generator and `t`-structure.
* `RelativeWeakApprox.OpenClosedFrame.exists_paperData`: the open/closed step of LP26
  Theorem 1.1 at arbitrary endpoint data.

## Implementation notes

`CompactGeneratorsClassicallyGenerate` is a hypothesis of the theorems here; it is proved from
AxiomMath's
`isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated`
(StacksFrontier, `CategoryTheory/Triangulated/CompactObjects/CompactGenerators.lean`) in
`FourierMukai/CategoricalPreliminaries/CellApproximationDischarge.lean`
(`RelativeFM.Spaces.Stacks.tag09SRPaper`).

## References

* A. Neeman, *Bounded t-structures on the category of perfect complexes*, Acta Math. 233 (2024),
  Definition 2.9 and Corollary 2.8.
* Stacks Project, Tag 09SR.
-/

@[expose] public section

namespace RelativeWeakApprox

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeFM RelativeWeakApprox.PaperM2
open RelativeFM.Spaces.AppendixA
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

section Abstract

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Stacks 09SR and Neeman's preferred class -/

/-- **Stacks Tag 09SR**, direction (2) ⇒ (1), for a single generator: in a
triangulated category with small coproducts, a compact object detecting zero by
its shifts classically generates the compact objects.

AxiomMath/Stacks, namespace `CategoryTheory.Pretriangulated`:
`isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated`,
with `IsCompactObject.{v}` rendered by `IsCompactAb` and
`(ObjectProperty.singleton E).IsWeakTriangulatedGenerator` by `IsPaperGenerator E`.
The coproduct hypothesis of the tag is the antecedent.  Like AxiomMath's theorem, it is
stated for a triangulated `C` (`IsTriangulated C`, the octahedron axiom), so it is exactly as
strong as the tag (`Spaces.Stacks.tag09SRPaper`). -/
def CompactGeneratorsClassicallyGenerate (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [CategoryTheory.IsTriangulated C] : Prop :=
  HasCoproducts.{v} C →
    ∀ G : C, IsCompactAb G → IsPaperGenerator G → IsClassicalGeneratorOnCompacts G

/-- Generator change with the thick-generation hypotheses supplied by
Stacks 09SR. -/
theorem exists_changeGenerator_of_compactGeneratorsClassicallyGenerate
    [CategoryTheory.IsTriangulated C] [HasCoproducts.{v} C]
    (h09 : CompactGeneratorsClassicallyGenerate C)
    (W : PaperWeakApproximationData C) {H : C}
    (hHc : IsCompactAb H) (hHg : IsPaperGenerator H) :
    ∃ W' : PaperWeakApproximationData C, W'.G = H ∧ W'.t = W.t :=
  exists_changeGenerator W hHc hHg
    (h09 inferInstance H hHc hHg W.G W.G_compact)
    (h09 inferInstance W.G W.G_compact W.G_paperGenerates H hHc)

/-- **Neeman, Corollary 2.8, preferred-class form.**  Under Stacks 09SR a
`t`-structure in the preferred class is boundedly equivalent to the
`t`-structure compactly generated by any compact zero-detecting object. -/
theorem tStructureEquivalent_of_inPreferredClass
    [CategoryTheory.IsTriangulated C] [HasCoproducts.{v} C]
    (h09 : CompactGeneratorsClassicallyGenerate C)
    {t tH : TStructure C} (ht : InPreferredClass t) {H : C}
    (hHc : IsCompactAb H) (hHg : IsPaperGenerator H)
    (hgenH : tH.le 0 = Coprod (shiftTail H 0)) : TStructureEquivalent t tH := by
  obtain ⟨G, tG, hGc, hGg, hgenG, hteq⟩ := ht
  exact tStructureEquivalent_trans hteq
    (tStructureEquivalent_of_isClassicalGeneratorOnCompacts tG tH G H hgenG hgenH
      (h09 inferInstance G hGc hGg) (h09 inferInstance H hHc hHg) hGc hHc)

/-- Approximation data at a preferred `t`-structure can be moved to any
compactly generated `t`-structure with any compact zero-detecting generator:
generator change followed by `t`-structure change. -/
theorem exists_paperData_at_generated
    [CategoryTheory.IsTriangulated C] [HasCoproducts.{v} C]
    (h09 : CompactGeneratorsClassicallyGenerate C)
    (W : PaperWeakApproximationData C) (hpref : InPreferredClass W.t)
    {H : C} (tH : TStructure C)
    (hHc : IsCompactAb H) (hHg : IsPaperGenerator H)
    (hgenH : tH.le 0 = Coprod (shiftTail H 0)) :
    ∃ W' : PaperWeakApproximationData C, W'.G = H ∧ W'.t = tH := by
  obtain ⟨W₁, hG₁, ht₁⟩ :=
    exists_changeGenerator_of_compactGeneratorsClassicallyGenerate h09 W hHc hHg
  have heq : TStructureEquivalent W₁.t tH := by
    rw [ht₁]
    exact tStructureEquivalent_of_inPreferredClass h09 hpref hHc hHg hgenH
  exact ⟨W₁.rebaseTStructure tH heq, hG₁, rfl⟩

end Abstract

/-! ### Recollement frames without approximation packages -/

section Frame

variable {DZ : Type uZ} {DX : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} DX] [Category.{v} DU]
  [Preadditive DZ] [Preadditive DX] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject DX] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift DX ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor DX n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated DX] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated DX]
  [CategoryTheory.IsTriangulated DU]

variable (DZ DX DU) in
/-- **LP26 Lemma 4.3 (`lem:normalize`) / Setup 4.4 (`setup:standing`) data
without approximation packages.**  This is `PaperM2.OpenEndpointSetup` with the
open approximation package `approxU` replaced by compactness and zero
detection of the open generator `G_U`.  No field mentions weak
approximability of any of the three categories. -/
structure OpenClosedFrame where
  /-- The recollement `D_Z → D → D_U`. -/
  R : Recollement DZ DX DU
  /-- The middle `t`-structure, compactly generated by the normalized generator. -/
  tD : TStructure DX
  /-- The closed `t`-structure, compactly generated by `i^*` of it. -/
  tZ : TStructure DZ
  /-- The open `t`-structure, compactly generated by `G_U`. -/
  tU : TStructure DU
  /-- The open generator. -/
  GU : DU
  GU_compact : IsCompactAb GU
  GU_paperGenerates : IsPaperGenerator GU
  /-- A compact generator of the middle category (LP26 Lemma 4.3). -/
  G' : DX
  G'_compact : IsCompactAb G'
  G'_paperGenerates : IsPaperGenerator G'
  /-- The normalizing shift of LP26 Lemma 4.3(1). -/
  m : ℤ
  jStar_G'_mem : tU.le m (R.jStar.obj G')
  [normalized_biproduct : HasBinaryBiproduct (G'⟦m⟧) (R.jShriek.obj GU)]
  tD_compactlyGenerated :
    tD.le 0 = Coprod (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0)
  tZ_compactlyGenerated :
    tZ.le 0 = Coprod (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0)
  tU_compactlyGenerated : tU.le 0 = Coprod (shiftTail GU 0)

attribute [instance] OpenClosedFrame.normalized_biproduct

namespace OpenClosedFrame

variable (F : OpenClosedFrame DZ DX DU)

include F

/-- The normalized middle generator `G'[m] ⊕ j_!G_U`. -/
abbrev normalizedGenerator : DX := F.G'⟦F.m⟧ ⊞ F.R.jShriek.obj F.GU

theorem normalizedGenerator_compact : IsCompactAb F.normalizedGenerator :=
  isCompactAb_normalizedGenerator F.R F.G' F.GU F.m F.G'_compact F.GU_compact

theorem normalizedGenerator_paperGenerates : IsPaperGenerator F.normalizedGenerator :=
  (isPaperGenerator_biprod_shift_jShriek F.R F.G' F.GU F.m F.G'_paperGenerates).1

/-- `i^*` of the normalized generator is compact: `i^*` is left adjoint to
`i_*`, which preserves coproducts because it is itself a left adjoint
(`i_* ⊣ i^!`). -/
theorem closedGenerator_compact : IsCompactAb (F.R.iStar.obj F.normalizedGenerator) :=
  isCompactAb_leftAdjoint_obj' F.R.iStarAdj F.normalizedGenerator_compact
    (fun _ => F.R.iLowerAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape)

theorem closedGenerator_paperGenerates :
    IsPaperGenerator (F.R.iStar.obj F.normalizedGenerator) :=
  (isPaperGenerator_biprod_shift_jShriek F.R F.G' F.GU F.m F.G'_paperGenerates).2

/-- Complete a frame with an open approximation package matched exactly. -/
def toOpenEndpointSetup (WU : PaperWeakApproximationData DU)
    (ht : WU.t = F.tU) (hG : WU.G = F.GU) :
    PaperM2.OpenEndpointSetup DZ DX DU where
  R := F.R
  tD := F.tD
  tZ := F.tZ
  tU := F.tU
  approxU := WU
  GU := F.GU
  G' := F.G'
  G'_compact := F.G'_compact
  G'_paperGenerates := F.G'_paperGenerates
  m := F.m
  jStar_G'_mem := F.jStar_G'_mem
  tD_compactlyGenerated := F.tD_compactlyGenerated
  tZ_compactlyGenerated := F.tZ_compactlyGenerated
  tU_compactlyGenerated := F.tU_compactlyGenerated
  approxU_t := ht
  approxU_G := hG

/-- **LP26 Theorem 1.1 at arbitrary endpoint packages.**  Given a frame,
approximation data on the two ends at any `t`-structures in Neeman's preferred
class (with arbitrary generators), Stacks 09SR on the three categories, and
positive Hom vanishing between compacts of the middle, the middle category
admits approximation data at **any** preferred `t`-structure `sD`. -/
theorem exists_paperData
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} DX] [HasCoproducts.{v} DU]
    (h09Z : CompactGeneratorsClassicallyGenerate DZ)
    (h09X : CompactGeneratorsClassicallyGenerate DX)
    (h09U : CompactGeneratorsClassicallyGenerate DU)
    (WZ : PaperWeakApproximationData DZ) (hZ : InPreferredClass WZ.t)
    (WU : PaperWeakApproximationData DU) (hU : InPreferredClass WU.t)
    (hvan : CompactHomZeroAtTop DX)
    (sD : TStructure DX) (hD : InPreferredClass sD) :
    ∃ W : PaperWeakApproximationData DX, W.t = sD := by
  obtain ⟨WZ', hGZ, htZ⟩ := exists_paperData_at_generated h09Z WZ hZ F.tZ
    F.closedGenerator_compact F.closedGenerator_paperGenerates F.tZ_compactlyGenerated
  obtain ⟨WU', hGU, htU⟩ := exists_paperData_at_generated h09U WU hU F.tU
    F.GU_compact F.GU_paperGenerates F.tU_compactlyGenerated
  let M := (F.toOpenEndpointSetup WU' htU hGU).toPaperSetupMainMinimal
    (DZ := DZ) (DX := DX) (DU := DU) WZ' htZ hGZ
  obtain ⟨W, ht, _⟩ :=
    PaperM2.PaperSetupMainMinimal.exists_paperData_of_compactHomZeroAtTop M hvan
  have heq : TStructureEquivalent W.t sD := by
    apply tStructureEquivalent_symm
    rw [ht]
    exact tStructureEquivalent_of_inPreferredClass h09X hD
      F.normalizedGenerator_compact F.normalizedGenerator_paperGenerates
      F.tD_compactlyGenerated
  exact ⟨W.rebaseTStructure sD heq, rfl⟩

end OpenClosedFrame

end Frame

end

end RelativeWeakApprox
