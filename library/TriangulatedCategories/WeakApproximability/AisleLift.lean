/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Tactic
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Aisle
public import TriangulatedCategories.WeakApproximability.Closure
public import TriangulatedCategories.WeakApproximability.Functoriality
public import TriangulatedCategories.WeakApproximability.GluedTExact
public import TriangulatedCategories.WeakApproximability.IteratedApproximation
public import TriangulatedCategories.WeakApproximability.PLift
public import TriangulatedCategories.WeakApproximability.Recollement
public import TriangulatedCategories.WeakApproximability.Shift

/-!
# Lifts to aisles along a recollement

Let `D_Z → D → D_U` be a recollement with a glued `t`-structure on `D`, and `P` a class of objects
of `D`.  A *`P`-lift* (`PLift`) of a morphism `f' : E' ⟶ i^*Y` is a morphism `q : E ⟶ Y` with
`E ∈ P` and an isomorphism `θ : i^*E ≅ E'` such that `i^*q = f' ∘ θ`.  This file lifts the morphisms
from the shifts of `i^*G`, for an object `G` of `D` ([LP26, Lemma 4.6]): a triangle that
approximates `j^*Y` in `D_U`, moved to `D` by `j_!`, corrects `G[n]` to an object that maps to `Y`.

The three categories have a common Hom universe, as in
`library/TriangulatedCategories/WeakApproximability/Functoriality.lean`.  The source of the morphism
is transported along the canonical isomorphism `(i^*G)[n] ≅ i^*(G[n])`.

## Main definitions

* `DCAG.WeakApproximability.envelopeAndLe`: the class `P = ⟨G⟩^[-3A,3A] ∩ D^{≤A+1}`.

`PLift`, `envelope`, `gluedLe` and `Recollement` are in
`library/TriangulatedCategories/WeakApproximability/Defs.lean`.

## Main results

* `DCAG.WeakApproximability.nonempty_pLift_shift_iStar_obj`:
  every morphism from `(i^*G)[n]` to `i^*Y`, with `Y ∈ D^{≤A+1}` and `-A-1 ≤ n ≤ A`, has a `P`-lift
  for `P = ⟨G⟩^[-3A,3A] ∩ D^{≤A+1}`.

## References

* [LP26, Setup 4.4, Lemma 4.6]
-/

@[expose] public section

namespace DCAG.WeakApproximability


open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

universe v uZ uD uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]

/- The commuting condition of `PLift`
(`library/TriangulatedCategories/WeakApproximability/PLift.lean`) is
`iStar.map q = θ.hom ≫ f'`, i.e. `i^*q = f' ∘ θ`. -/

/-- The approximation of `j^*Y` in `D_U`, for `Y ∈ D^{≤A+1}` and weak approximation data
`(G_U, D_U^{≤0}, A)`: a distinguished triangle `W ⟶ j^*Y ⟶ V ⟶ W⟦1⟧` with
`W ∈ ⟨G_U⟩^[1-3A,2A+1] ∩ D_U^{≤A+1}` and `V ∈ D_U^{≤-2A}`.  It is iterated weak approximation
(`exists_distTriang_envelope_le_of_le_zero`), shifted. -/
theorem exists_distTriang_jStar_obj_envelope (R : Recollement DZ D DU)
    (WU : WeakApproximationData.{v} DU) (tD : TStructure D) (tZ : TStructure DZ)
    (hglue : tD.le 0 = gluedLe R.iStar R.jStar tZ WU.t 0)
    {Y : D} (hY : tD.le (WU.A + 1) Y) :
    ∃ (W V : DU) (w : W ⟶ R.jStar.obj Y) (c : R.jStar.obj Y ⟶ V)
      (d : V ⟶ W⟦(1 : ℤ)⟧),
      Triangle.mk w c d ∈ distTriang DU ∧
      envelope.{v} WU.G (1 - 3 * WU.A) (2 * WU.A + 1) W ∧
      WU.t.le (WU.A + 1) W ∧ WU.t.le (-2 * WU.A) V := by
  have hM : WU.t.le (WU.A + 1) (R.jStar.obj Y) :=
    le_jStar_obj_of_le R.iStar R.jStar tD tZ WU.t hglue (WU.A + 1) hY
  obtain ⟨W, V, w, c, d, hT, hW, hWa, hVa⟩ :=
    exists_distTriang_envelope_le_of_le WU hM (m := 3 * WU.A + 1) (by have := WU.A_pos; lia)
  refine ⟨W, V, w, c, d, hT, ?_, hWa, ?_⟩
  · rwa [show 1 - (3 * WU.A + 1) - WU.A + (WU.A + 1) = 1 - 3 * WU.A by ring,
      show WU.A + (WU.A + 1) = 2 * WU.A + 1 by ring] at hW
  · rwa [show WU.A + 1 - (3 * WU.A + 1) = -2 * WU.A by ring] at hVa

/-- For `V ∈ D_U^{≤-2A}` and `n ≤ A` every morphism `G⟦n⟧ ⟶ j_!V⟦1⟧` is zero.  It follows from the
bounds of the glued aisle and the vanishing of `Hom(G, D^{≤-A})`. -/
theorem eq_zero_of_shift_to_jShriek_obj_shift (R : Recollement DZ D DU)
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hglue : tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0)
    (G : D) {A : ℤ}
    (hvan : ∀ {Z : D}, tD.le (-A) Z → ∀ f : G ⟶ Z, f = 0)
    {V : DU} (hV : tU.le (-2 * A) V) {n : ℤ} (hn : n ≤ A)
    (f : G⟦n⟧ ⟶ R.jShriek.obj V⟦(1 : ℤ)⟧) : f = 0 := by
  have hjV : tD.le (-2 * A) (R.jShriek.obj V) :=
    le_jShriek_obj_of_le R.iStar R.jShriek R.jStar tD tZ tU hglue
      R.jShriekAdj R.jShriekCompIStarIso (-2 * A) hV
  have hs : tD.le (n - 1 - 2 * A) (R.jShriek.obj V⟦1 - n⟧) :=
    tD.le_shift (-2 * A) (1 - n) (n - 1 - 2 * A) (by ring) _ hjV
  have hs' : tD.le (-A) (R.jShriek.obj V⟦1 - n⟧) :=
    tD.le_monotone (by lia) _ hs
  have htarget : tD.le (-A) ((R.jShriek.obj V⟦(1 : ℤ)⟧)⟦-n⟧) := by
    apply (tD.le (-A)).prop_of_iso
      ((shiftFunctorAdd' D (1 : ℤ) (-n) (1 - n) rfl).app (R.jShriek.obj V))
    exact hs'
  exact homZeroLeft_iff.mp ((homZeroLeft_shift_iff _ _ _).2 (homZeroLeft_iff.mpr (hvan htarget))) f

/-- The envelope bound for `j_!W`: if `j_!G_U ∈ ⟨G⟩^[0,0]` and `W ∈ ⟨G_U⟩^[a,b]`, then
`j_!W ∈ ⟨G⟩^[a,b]`. -/
theorem envelope_jShriek_obj [HasCoproducts.{v} D]
    (R : Recollement DZ D DU) (GU : DU) (G : D)
    (hGU : envelope.{v} G 0 0 (R.jShriek.obj GU)) {a b : ℤ} {W : DU}
    (hW : envelope.{v} GU a b W) :
    envelope.{v} G a b (R.jShriek.obj W) := by
  let (ι : Type v) : PreservesColimitsOfShape (Discrete ι) R.jShriek := by
    let := Adjunction.leftAdjoint_preservesColimits.{v, v} R.jShriekAdj
    infer_instance
  simpa only [add_zero] using envelope_add_map_obj R.jShriek GU G a b 0 0 hGU hW

/-- The class `P = ⟨G⟩^[-B,B] ∩ D^{≤K}`, with `K = A+1` and `B = 3*A` ([LP26, Setup 4.4]). -/
def envelopeAndLe (G : D) (tD : TStructure D) (A : ℤ) : ObjectProperty D := fun E ↦
  envelope.{v} G (-3 * A) (3 * A) E ∧ tD.le (A + 1) E

omit [CategoryTheory.IsTriangulated D] in
/-- `E` is in `envelopeAndLe G tD A` if and only if `E ∈ ⟨G⟩^[-3A,3A]` and `E ∈ D^{≤ A + 1}`. -/
theorem envelopeAndLe_iff {G : D} {tD : TStructure D} {A : ℤ} {E : D} :
    envelopeAndLe G tD A E ↔ envelope.{v} G (-3 * A) (3 * A) E ∧ tD.le (A + 1) E :=
  .rfl

/-- Let `W ⟶ j^*Y ⟶ V ⟶ W⟦1⟧` be a distinguished triangle of `D_U` and `g : X ⟶ i_*i^*Y` a morphism
such that every morphism `X ⟶ j_!V⟦1⟧` is zero.  Then there are a distinguished triangle
`j_!W ⟶ Q ⟶ X ⟶ j_!W⟦1⟧`, with second morphism `β`, and a morphism `q : Q ⟶ Y` with
`β ≫ g = q ≫ η_Y`, where `η` is the unit of `i^* ⊣ i_*`. -/
theorem exists_distTriang_jShriek_obj_comp_eq_comp_unit (R : Recollement DZ D DU) {X Y : D}
    {W V : DU} {w : W ⟶ R.jStar.obj Y} {c : R.jStar.obj Y ⟶ V} {d : V ⟶ W⟦(1 : ℤ)⟧}
    (hT : Triangle.mk w c d ∈ distTriang DU) (g : X ⟶ R.iLower.obj (R.iStar.obj Y))
    (hzero : ∀ f : X ⟶ R.jShriek.obj V⟦(1 : ℤ)⟧, f = 0) :
    ∃ (Q : D) (α : R.jShriek.obj W ⟶ Q) (β : Q ⟶ X) (γ : X ⟶ R.jShriek.obj W⟦(1 : ℤ)⟧)
      (q : Q ⟶ Y), Triangle.mk α β γ ∈ distTriang D ∧ β ≫ g = q ≫ R.iStarAdj.unit.app Y := by
  let J : Triangle D := R.jShriek.mapTriangle.obj (Triangle.mk w c d)
  have hJ : J ∈ distTriang D := R.jShriek.map_distinguished _ hT
  let S : Triangle D := (Triangle.shiftFunctor D (1 : ℤ)).obj J
  have hS : S ∈ distTriang D := Triangle.shift_distinguished J hJ (1 : ℤ)
  -- `Hom(X, -)` on the shifted triangle: `g ≫ δ = -z ≫ j_!(w)[1]`.
  let ξ : X ⟶ R.jShriek.obj (R.jStar.obj Y)⟦(1 : ℤ)⟧ := g ≫ R.firstConnecting.app Y
  obtain ⟨(z : X ⟶ R.jShriek.obj W⟦(1 : ℤ)⟧),
    (hz : ξ = z ≫ ((1 : ℤ).negOnePow • (R.jShriek.map w)⟦(1 : ℤ)⟧'))⟩ :=
    Triangle.coyoneda_exact₂ S hS ξ (hzero _)
  -- completing `-z` and rotating backwards twice: `j_!W → Q → X → j_!W[1]`.
  obtain ⟨Q, α, β, hTop⟩ := distinguished_cocone_triangle₂ (-z)
  simp only [Int.negOnePow_one, Units.neg_smul, one_smul] at hz
  have hcomm : (-z) ≫ (R.jShriek.map w)⟦(1 : ℤ)⟧' = g ≫ R.firstConnecting.app Y := by
    simpa only [ξ, Preadditive.neg_comp, Preadditive.comp_neg] using hz.symm
  obtain ⟨q, -, hq⟩ := complete_distinguished_triangle_morphism₂
    (Triangle.mk α β (-z)) _ hTop (R.first_distinguished Y)
    (R.jShriek.map w) g hcomm
  exact ⟨Q, α, β, -z, q, hTop, hq⟩

/-- If the first object of a distinguished triangle is of the form `j_!W`, then `i^*` maps its
second morphism to an isomorphism. -/
theorem isIso_iStar_map_of_distTriang_jShriek_obj (R : Recollement DZ D DU) {W : DU} {Q X : D}
    {α : R.jShriek.obj W ⟶ Q} {β : Q ⟶ X} {γ : X ⟶ R.jShriek.obj W⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α β γ ∈ distTriang D) : IsIso (R.iStar.map β) := by
  let T := R.iStar.mapTriangle.obj (Triangle.mk α β γ)
  have hT' : T ∈ distTriang DZ := R.iStar.map_distinguished _ hT
  exact (T.isZero₁_iff_isIso₂ hT').1 (R.isZero_iStar_jShriek W)

omit [IsTriangulated D] in
/-- An extension of `G⟦n⟧`, `-A-1 ≤ n ≤ A`, by an object of `⟨G⟩^[-3A,3A] ∩ D^{≤A+1}` is in
`⟨G⟩^[-3A,3A] ∩ D^{≤A+1}`, if `G ∈ D^{≤0}` and `A > 0`. -/
theorem envelopeAndLe_of_distTriang_shift (G : D) (tD : TStructure D) {A : ℤ} (hA : 0 < A)
    (hG : tD.le 0 G) {n : ℤ} (hn₁ : -A - 1 ≤ n) (hn₂ : n ≤ A) {T : Triangle D}
    (hT : T ∈ distTriang D) (e : T.obj₃ ≅ G⟦n⟧) (h₁ : envelopeAndLe G tD A T.obj₁) :
    envelopeAndLe G tD A T.obj₂ := by
  have hGn : envelope.{v} G (-3 * A) (3 * A) (G⟦n⟧) := by
    apply envelope_mono G (a := -A) (b := A + 1) (by lia) (by lia)
    apply shiftInterval_le_envelope
    refine shiftInterval_iff.mpr ⟨-n, by lia, by lia, ⟨?_⟩⟩
    rw [neg_neg]
  have hGa : tD.le (A + 1) (G⟦n⟧) :=
    tD.le_monotone (by lia) _ (tD.le_shift 0 n (-n) (by lia) G hG)
  let _ := envelope_isTriangulatedClosed₂ G (-3 * A) (3 * A)
  exact ⟨(envelope.{v} G (-3 * A) (3 * A)).ext_of_isTriangulatedClosed₂ T hT h₁.1
      ((envelope.{v} G (-3 * A) (3 * A)).prop_of_iso e.symm hGn),
    (tD.isLE₂ T hT (A + 1) ⟨h₁.2⟩ ⟨(tD.le (A + 1)).prop_of_iso e.symm hGa⟩).le⟩

/-- **Lifts of morphisms from the shifts of `i^*G`** ([LP26, Lemma 4.6];
`GluingSetup.nonempty_pLift_shift_iStar_obj` is the case of a `GluingSetup`).  Every morphism from
`(i^*G)[n]` to `i^*Y`, with `Y ∈ D^{≤A+1}` and `-A-1 ≤ n ≤ A`, has a `P`-lift for
`P = ⟨G⟩^[-3A,3A] ∩ D^{≤A+1}`.

The weak approximation data on `D_U` supplies the common bound `A`; `hG_le`,
`hGU`, and `hvan` are respectively the statements `G ∈ D^{≤0}`,
`j_!G_U ∈ ⟨G⟩^[0,0]`, and `Hom(G,D^{≤-A}) = 0`.  The glued aisle
is specified by `hglue`.  Small coproducts in `D` are needed by the
general functoriality theorem for envelopes.  No additional
recollement compatibility is assumed.  “Admits a lift” is rendered as
`Nonempty (PLift ...)`, because `PLift` contains categorical data and the
existence theorems for distinguished triangles eliminate only into `Prop`. -/
theorem nonempty_pLift_shift_iStar_obj [HasCoproducts.{v} D]
    (R : Recollement DZ D DU) (WU : WeakApproximationData.{v} DU)
    (tD : TStructure D) (tZ : TStructure DZ)
    (hglue : tD.le 0 = gluedLe R.iStar R.jStar tZ WU.t 0)
    (G : D) (hG_le : tD.le 0 G)
    (hGU : envelope.{v} G 0 0 (R.jShriek.obj WU.G))
    (hvan : ∀ {Z : D}, tD.le (-WU.A) Z → ∀ f : G ⟶ Z, f = 0)
    {Y : D} (hY : tD.le (WU.A + 1) Y) {n : ℤ}
    (hn₁ : -WU.A - 1 ≤ n) (hn₂ : n ≤ WU.A)
    (f' : (R.iStar.obj G)⟦n⟧ ⟶ R.iStar.obj Y) :
    Nonempty (PLift R.iStar (envelopeAndLe G tD WU.A) f') := by
  obtain ⟨W, V, w, c, d, hT, hW, hWa, hV⟩ :=
    exists_distTriang_jStar_obj_envelope R WU tD tZ hglue hY
  let f₀ : R.iStar.obj (G⟦n⟧) ⟶ R.iStar.obj Y :=
    (R.iStar.commShiftIso n).hom.app G ≫ f'
  obtain ⟨Q, α, β, γ, q, hTop, hq⟩ := exists_distTriang_jShriek_obj_comp_eq_comp_unit R hT
    (R.iStarAdj.homEquiv _ _ f₀)
    (eq_zero_of_shift_to_jShriek_obj_shift R tD tZ WU.t hglue G hvan hV hn₂)
  have hβ : IsIso (R.iStar.map β) := isIso_iStar_map_of_distTriang_jShriek_obj R hTop
  let θ : R.iStar.obj Q ≅ (R.iStar.obj G)⟦n⟧ :=
    asIso (R.iStar.map β) ≪≫ (R.iStar.commShiftIso n).app G
  have hq' : R.iStar.map q = R.iStar.map β ≫ f₀ := by
    apply (R.iStarAdj.homEquiv _ _).injective
    rw [R.iStarAdj.homEquiv_naturality_left, hq, R.iStarAdj.homEquiv_unit,
      R.iStarAdj.unit_naturality]
  have hJW : envelopeAndLe G tD WU.A (R.jShriek.obj W) :=
    ⟨envelope_mono G (by have := WU.A_pos; lia) (by have := WU.A_pos; lia) _
        (envelope_jShriek_obj R WU.G G hGU hW),
      le_jShriek_obj_of_le R.iStar R.jShriek R.jStar tD tZ WU.t hglue
        R.jShriekAdj R.jShriekCompIStarIso (WU.A + 1) hWa⟩
  exact ⟨⟨Q, q, θ, envelopeAndLe_of_distTriang_shift G tD WU.A_pos hG_le hn₁ hn₂ hTop
    (Iso.refl _) hJW, by simp [hq', θ, f₀]⟩⟩

end DCAG.WeakApproximability
