/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.Generation.CompactObjects
public import TriangulatedCategories.WeakApproximability.AisleVanishing
public import TriangulatedCategories.WeakApproximability.CompactAb
public import TriangulatedCategories.WeakApproximability.GluedAisle
public import TriangulatedCategories.WeakApproximability.Recollement

/-!
# Eventual vanishing of morphisms into the shifts

For a recollement `D_Z → D → D_U`, let `G'` classically generate the compact objects of `D`, that
is, let every compact object be finitely built from `G'` (`IsClassicalGeneratorOnCompacts`), and let
`Hom(G', G'[n]) = 0` for `n ≫ 0`.  Then `Hom(X, Y[n]) = 0` for `n ≫ 0` for all compact `X` and `Y`,
in particular for `X = Y = G'[m] ⊕ j_!GU` with `GU` compact ([LP26, Lemma 4.3 (4)]).  Here `j_!GU`
is compact because the right adjoint `j^*` of `j_!` has itself a right adjoint `j_*`, so that it
preserves coproducts ([Nee96, Theorem 5.1]).

## Main definitions

* `DCAG.WeakApproximability.EventuallyHomZero`: `Hom(X,Y[n])` vanishes for all sufficiently
  large `n`, formulated morphismwise.
* `DCAG.WeakApproximability.eventuallyHomZeroSource`: Sources whose positive-shift Homs into
  `Y` eventually vanish.
* `DCAG.WeakApproximability.eventuallyHomZeroTarget`: Targets whose positive-shift Homs from
  `X` eventually vanish.
* `DCAG.WeakApproximability.IsClassicalGeneratorOnCompacts`: every compact object
  (`IsCompactAb.{w}`) belongs to the finite thick envelope of `G`.

## Main results

* `DCAG.WeakApproximability.eventuallyHomZero_biprod_shift_jShriek`: if `G'` classically
  generates the compact objects, `Hom(G', G'[n]) = 0` for `n ≫ 0`, and `GU` is compact, then
  `G'[m] ⊕ j_!GU` has eventually vanishing positive self-shift Homs.

A compact generator classically generates the compact objects ([Stacks, Tag 09SR]).  So the last
statement holds for every compact generator `G'` with `Hom(G', G'[n]) = 0` for `n ≫ 0`:
`DCAG.WeakApproximability.eventually_hom_biprod_shift_jShriek_eq_zero`
(`library/TriangulatedCategories/WeakApproximability/Gluing.lean`).

## References

* [LP26, Lemma 4.3 (4)]
* [Nee96, Theorem 5.1]
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `Hom(X,Y[n])` vanishes for all sufficiently large `n`, formulated
morphismwise. -/
def EventuallyHomZero (X Y : C) : Prop :=
  ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : X ⟶ Y⟦n⟧, f = 0

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The Homs from `X` to `Y` eventually vanish if and only if `Hom(X, Y⟦n⟧) = 0` for all `n`
greater than or equal to some `N`. -/
theorem eventuallyHomZero_iff {X Y : C} :
    EventuallyHomZero X Y ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : X ⟶ Y⟦n⟧, f = 0 :=
  .rfl

/-- Sources whose positive-shift Homs into `Y` eventually vanish. -/
def eventuallyHomZeroSource (Y : C) : ObjectProperty C :=
  fun X ↦ EventuallyHomZero X Y

/-- Targets whose positive-shift Homs from `X` eventually vanish. -/
def eventuallyHomZeroTarget (X : C) : ObjectProperty C :=
  fun Y ↦ EventuallyHomZero X Y

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- `Hom(0, Y⟦n⟧)` vanishes for all sufficiently large `n`. -/
lemma eventuallyHomZero_zero_source (Y : C) : EventuallyHomZero (0 : C) Y :=
  ⟨0, fun _ _ f ↦ (isZero_zero C).eq_of_src f 0⟩

omit [Pretriangulated C] in
/-- `Hom(X, 0⟦n⟧)` vanishes for all sufficiently large `n`. -/
lemma eventuallyHomZero_zero_target (X : C) : EventuallyHomZero X (0 : C) :=
  ⟨0, fun n _ f ↦ ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt f 0⟩

instance (Y : C) : (eventuallyHomZeroSource Y).IsClosedUnderIsomorphisms where
  of_iso {X Z} e := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun n hn f ↦ ?_⟩
    rw [← cancel_epi e.hom, comp_zero]
    exact hN n hn (e.hom ≫ f)

instance (X : C) : (eventuallyHomZeroTarget X).IsClosedUnderIsomorphisms where
  of_iso {Y Z} e := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun n hn f ↦ ?_⟩
    rw [← cancel_mono ((shiftFunctor C n).mapIso e).inv, zero_comp]
    exact hN n hn (f ≫ ((shiftFunctor C n).mapIso e).inv)

omit [HasZeroObject C] [Pretriangulated C] in
/-- If `Hom(X, Y⟦n⟧)` vanishes for all sufficiently large `n`, then so does `Hom(X⟦s⟧, Y⟦n⟧)`, for
every integer `s`. -/
lemma eventuallyHomZero_source_shift {X Y : C} (s : ℤ)
    (h : EventuallyHomZero X Y) : EventuallyHomZero (X⟦s⟧) Y := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + s, fun n hn f ↦ ?_⟩
  refine (homZeroLeft_shift_iff _ _ _).2 (fun g ↦ ?_) f
  rw [← cancel_mono ((shiftFunctorAdd' C n (-s) (n - s) (by lia)).app Y).inv, zero_comp]
  exact hN (n - s) (by lia) _

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- If `Hom(X, Y⟦n⟧)` vanishes for all sufficiently large `n`, then so does `Hom(X, Y⟦s⟧⟦n⟧)`, for
every integer `s`. -/
lemma eventuallyHomZero_target_shift {X Y : C} (s : ℤ)
    (h : EventuallyHomZero X Y) : EventuallyHomZero X (Y⟦s⟧) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N - s, fun n hn f ↦ ?_⟩
  let e := (shiftFunctorAdd' C s n (s + n) rfl).app Y
  rw [← cancel_mono e.inv, zero_comp]
  exact hN (s + n) (by lia) (f ≫ e.inv)

instance (Y : C) : (eventuallyHomZeroSource Y).IsStableUnderShift ℤ where
  isStableUnderShiftBy s := ⟨fun _ ↦ eventuallyHomZero_source_shift s⟩

instance (X : C) : (eventuallyHomZeroTarget X).IsStableUnderShift ℤ where
  isStableUnderShiftBy s := ⟨fun _ ↦ eventuallyHomZero_target_shift s⟩

instance (Y : C) : (eventuallyHomZeroSource Y).IsStableUnderRetracts where
  of_retract {X Z} r := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun n hn f ↦ ?_⟩
    rw [← cancel_epi r.r, comp_zero]
    exact hN n hn (r.r ≫ f)

instance (X : C) : (eventuallyHomZeroTarget X).IsStableUnderRetracts where
  of_retract {Y Z} r := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun n hn f ↦ ?_⟩
    have hf : f ≫ (r.i⟦n⟧') = 0 := hN n hn _
    rw [← cancel_mono (r.i⟦n⟧'), zero_comp]
    exact hf

instance (Y : C) : (eventuallyHomZeroSource Y).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ by
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₃, hN₃⟩ := h₃
    refine ⟨max N₁ N₃, fun n hn f ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f
      (hN₁ n (le_trans (le_max_left _ _) hn) _)
    rw [hN₃ n (le_trans (le_max_right _ _) hn) g, comp_zero])

instance (X : C) : (eventuallyHomZeroTarget X).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ by
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₃, hN₃⟩ := h₃
    refine ⟨max N₁ N₃, fun n hn f ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂
      ((CategoryTheory.shiftFunctor (Triangle C) n).obj T)
      (T.shift_distinguished hT n) f (hN₃ n (le_trans (le_max_right _ _) hn) _)
    have hg : g = (0 : X ⟶ ((CategoryTheory.shiftFunctor (Triangle C) n).obj T).obj₁) :=
      hN₁ n (le_trans (le_max_left _ _) hn) g
    rw [hg]
    exact zero_comp)

/-- Eventual vanishing in all sources of the finite thick envelope, with the
generator itself as target. -/
theorem eventuallyHomZero_source_of_mem_triangEnvelope {G X : C}
    (hG : EventuallyHomZero G G)
    (hX : (ObjectProperty.singleton G).triangEnvelope X) :
    EventuallyHomZero X G := by
  let : (eventuallyHomZeroSource G).ContainsZero :=
    ⟨⟨0, isZero_zero C, eventuallyHomZero_zero_source G⟩⟩
  let : (eventuallyHomZeroSource G).IsTriangulated := {}
  have hle : (ObjectProperty.singleton G).triangEnvelope ≤ eventuallyHomZeroSource G :=
    (ObjectProperty.triangEnvelope_le_iff (ObjectProperty.singleton G)).2 (by
      intro Z hZ
      obtain rfl : G = Z := (ObjectProperty.singleton_iff _ _).1 hZ
      exact hG)
  exact hle X hX

/-- Eventual vanishing for every pair of objects in the finite thick envelope of `G`. -/
theorem eventuallyHomZero_of_mem_triangEnvelope {G X Y : C}
    (hG : EventuallyHomZero G G)
    (hX : (ObjectProperty.singleton G).triangEnvelope X)
    (hY : (ObjectProperty.singleton G).triangEnvelope Y) :
    EventuallyHomZero X Y := by
  have hXG : EventuallyHomZero X G :=
    eventuallyHomZero_source_of_mem_triangEnvelope hG hX
  let : (eventuallyHomZeroTarget X).ContainsZero :=
    ⟨⟨0, isZero_zero C, eventuallyHomZero_zero_target X⟩⟩
  let : (eventuallyHomZeroTarget X).IsTriangulated := {}
  have hle : (ObjectProperty.singleton G).triangEnvelope ≤ eventuallyHomZeroTarget X :=
    (ObjectProperty.triangEnvelope_le_iff (ObjectProperty.singleton G)).2 (by
      intro Z hZ
      obtain rfl : G = Z := (ObjectProperty.singleton_iff _ _).1 hZ
      exact hXG)
  exact hle Y hY

/-- The object `G` classically generates the compact objects: every compact object
(`IsCompactAb.{w}`) belongs to the thick envelope of `G`.  A compact zero-detecting `G` has this
property (`CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting`,
[Stacks, Tag 09SR]). -/
def IsClassicalGeneratorOnCompacts (G : C) : Prop :=
  ∀ X : C, IsCompactAb.{w} X → (ObjectProperty.singleton G).triangEnvelope X

/-- `G` classically generates the compact objects if and only if every compact object lies in the
thick envelope of `G`. -/
theorem isClassicalGeneratorOnCompacts_iff {G : C} :
    IsClassicalGeneratorOnCompacts.{w} G ↔
      ∀ X, IsCompactAb.{w} X → (ObjectProperty.singleton G).triangEnvelope X :=
  Iff.rfl

/-- If `G` classically generates the compact objects and `Hom(G, G[n]) = 0` for `n ≫ 0`, then
`Hom(X, Y[n]) = 0` for `n ≫ 0` for all compact `X` and `Y`. -/
theorem eventuallyHomZero_of_compact {G X Y : C} (hG : EventuallyHomZero G G)
    (hgen : IsClassicalGeneratorOnCompacts.{v} G)
    (hX : IsCompactAb.{v} X) (hY : IsCompactAb.{v} Y) :
    EventuallyHomZero X Y :=
  eventuallyHomZero_of_mem_triangEnvelope hG (hgen X hX) (hgen Y hY)

universe uD

variable {D : Type uD} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [Pretriangulated D] in
/-- A left adjoint transports the positive-shift vanishing bound to maps from
negative shifts through its right adjoint. Only the left adjoint's `CommShift`
structure is used; no shift-compatibility of the adjunction is assumed. -/
lemma hom_zero_of_adjunction_of_eventuallyHomZero
    (F : C ⥤ D) (H : D ⥤ C) [F.CommShift ℤ] [F.Additive] (adj : F ⊣ H) {X : C} {Y : D}
    {N n : ℤ} (h : ∀ k : ℤ, N ≤ k → ∀ f : F.obj X ⟶ Y⟦k⟧, f = 0) (hn : N ≤ n)
    (g : X⟦-n⟧ ⟶ H.obj Y) : g = 0 := by
  let g' : F.obj (X⟦-n⟧) ⟶ Y := (adj.homEquiv _ _).symm g
  let e := (F.commShiftIso (-n)).app X
  have he : e.inv ≫ g' = 0 :=
    (homZeroLeft_shift_iff _ _ _).2 (by rw [neg_neg]; exact h n hn) _
  have hg' : g' = 0 := by
    rw [← cancel_epi e.inv, comp_zero]
    exact he
  exact (adj.homEquiv _ _).symm.injective (by
    simpa only [g', Adjunction.homEquiv_counit, F.map_zero, zero_comp] using hg')

/-- Membership of a binary biproduct in a strictly full triangulated property. -/
lemma prop_biprod_of_isTriangulated (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {X Y : C} [HasBinaryBiproduct X Y]
    (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  P.prop_of_iso (biprod.isoProd X Y).symm (P.prop_prod X Y hX hY)

/-- Membership of a biproduct in a finite thick envelope. -/
lemma triangEnvelope_biprod [CategoryTheory.IsTriangulated C] (G X Y : C)
    [HasBinaryBiproduct X Y]
    (hX : (ObjectProperty.singleton G).triangEnvelope X)
    (hY : (ObjectProperty.singleton G).triangEnvelope Y) :
    (ObjectProperty.singleton G).triangEnvelope (X ⊞ Y) :=
  prop_biprod_of_isTriangulated _ hX hY

section RecollementApplications

universe uZ uU

variable {DZ : Type uZ} {DD : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} DD] [Category.{v} DU]
  [Preadditive DZ] [Preadditive DD] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject DD] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift DD ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor DD n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated DD] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated DD]
  [CategoryTheory.IsTriangulated DU]

/-- If `GU` is compact and compact objects are classically generated by `G'` in the relative
sense `hgen`, then
`G = G'[m] ⊞ j_!GU` has eventually vanishing positive self-shift Homs.

No separate compactness or generation hypothesis on `G` is needed: its two
summands belong to the finite thick envelope of `G'`, and that envelope is
closed under shifts and binary biproducts. -/
theorem eventuallyHomZero_biprod_shift_jShriek (R : Recollement DZ DD DU) (G' : DD) (GU : DU)
    (m : ℤ)
    (hG' : EventuallyHomZero G' G')
    (hgen : IsClassicalGeneratorOnCompacts.{v} G')
    (hGUcompact : IsCompactAb.{v} GU) :
    EventuallyHomZero (G'⟦m⟧ ⊞ R.jShriek.obj GU) (G'⟦m⟧ ⊞ R.jShriek.obj GU) := by
  have hjCompact : IsCompactAb.{v} (R.jShriek.obj GU) :=
    recollement_jShriek_compact R hGUcompact
  have hG'mem : (ObjectProperty.singleton G').triangEnvelope G' :=
    ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff _ _).2 rfl)
  have hShift : (ObjectProperty.singleton G').triangEnvelope (G'⟦m⟧) :=
    (ObjectProperty.singleton G').triangEnvelope.le_shift m _ hG'mem
  have hmem : (ObjectProperty.singleton G').triangEnvelope
      (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
    triangEnvelope_biprod G' _ _ hShift (hgen _ hjCompact)
  exact eventuallyHomZero_of_mem_triangEnvelope hG' hmem hmem

end RecollementApplications

end DCAG.WeakApproximability
