/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AisleClosure
import FourierMukai.WeakApproximability.AisleLiftVanishing
import FourierMukai.WeakApproximability.GluedAisle
import FourierMukai.WeakApproximability.LiftableClosure
import FourierMukai.WeakApproximability.PLift
import FourierMukai.WeakApproximability.Functoriality
import FourierMukai.WeakApproximability.Shift
import FourierMukai.WeakApproximability.GeneratorBridge
import FourierMukai.Tags.Attribute

/-!
# Weak approximation with the paper's zero-detection generation

This module isolates the change from morphism separation (`IsGenerator`) to
zero detection (`IsPaperGenerator`). No other field of Definition 2.1 is
changed. The transport lemmas are the zero-detection counterparts of the
generation arguments in Lemma 4.3(2).

## Main definitions

The definitions of this subject that the statements of [LP26] use are in
`FourierMukai/WeakApproximability/Defs.lean`.

## Main results

* `RelativeWeakApprox.PaperM2.eventuallyHomZero_self_of_mem_triangEnvelope`: The forward
  finite-thick-envelope argument also uses no generation.
* `RelativeWeakApprox.PaperM2.isPaperGenerator_of_retract`: an object with a zero-detecting
  retract is zero-detecting.
* `RelativeWeakApprox.PaperM2.isPaperGenerator_shift`: a shift of a zero-detecting object is
  zero-detecting.
* `RelativeWeakApprox.PaperM2.isPaperGenerator_leftAdjoint_obj`: a left adjoint commuting with the
  shifts, whose right adjoint reflects zero objects, preserves zero detection.
* `RelativeWeakApprox.PaperM2.isPaperGenerator_biprod_shift_jShriek`: Lemma 4.3(2), generation part,
  with zero detection.
* `RelativeWeakApprox.PaperM2.isCompactAb_and_isPaperGenerator_biprod_shift_jShriek`: Lemma 4.3(2):
  `G'[m] ⊕ j_!G_U` is a compact generator of `D`, and `i^*` of it one of `D_Z`.
-/

@[expose] public section

namespace RelativeWeakApprox.PaperM2

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeWeakApprox

universe v u u' uZ uD uU

section Basic

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Weak approximation data at a larger bound.**  If `(G, T^{≤0}, A)` is weak approximation data
and `A ≤ A'`, then so is `(G, T^{≤0}, A')`. -/
theorem IsWeakApproximationData.mono {G : C} {t : TStructure C} {A A' : ℤ}
    (h : IsWeakApproximationData G t A) (hA : A ≤ A') : IsWeakApproximationData G t A' where
  A_pos := lt_of_lt_of_le h.A_pos hA
  G_compact := h.G_compact
  G_paperGenerates := h.G_paperGenerates
  G_mem_le := t.le_monotone hA G h.G_mem_le
  hom_vanishing := fun {Y} hY f => h.hom_vanishing (t.le_monotone (by lia) Y hY) f
  exists_triangle := by
    intro F hF
    obtain ⟨E, D, f, g, k, hT, hE, hD⟩ := h.exists_triangle F hF
    exact ⟨E, D, f, g, k, hT,
      envelope_mono G (a := -A) (b := A) (a' := -A') (b' := A') (by lia) hA E hE, hD⟩

/-- The triple of weak approximation data `W` satisfies the conditions of Definition 2.1 for every
larger bound, written with any `G`, `t` equal to `W`'s. -/
theorem PaperWeakApproximationData.isWeakApproximationData_of_eq (W : PaperWeakApproximationData C)
    {G : C} {t : TStructure C} {A : ℤ} (hG : W.G = G) (ht : W.t = t) (hA : W.A ≤ A) :
    IsWeakApproximationData G t A := by
  subst hG ht
  exact W.isWeakApproximationData.mono hA

/-- Weak approximation data at a larger bound (`IsWeakApproximationData.mono`). -/
def PaperWeakApproximationData.monoBound (W : PaperWeakApproximationData C)
    {A' : ℤ} (hA : W.A ≤ A') : PaperWeakApproximationData C where
  G := W.G
  t := W.t
  A := A'
  isWeakApproximationData := W.isWeakApproximationData.mono hA

@[simp] lemma PaperWeakApproximationData.monoBound_G
    (W : PaperWeakApproximationData C) {A' : ℤ} (hA : W.A ≤ A') :
    (W.monoBound hA).G = W.G := rfl

@[simp] lemma PaperWeakApproximationData.monoBound_t
    (W : PaperWeakApproximationData C) {A' : ℤ} (hA : W.A ≤ A') :
    (W.monoBound hA).t = W.t := rfl

@[simp] lemma PaperWeakApproximationData.monoBound_A
    (W : PaperWeakApproximationData C) {A' : ℤ} (hA : W.A ≤ A') :
    (W.monoBound hA).A = A' := rfl

/-- The self-vanishing argument uses none of the generation field. -/
theorem PaperWeakApproximationData.eventuallyHomZero_self
    (W : PaperWeakApproximationData C) : EventuallyHomZero W.G W.G := by
  refine ⟨2 * W.A, fun n hn f => W.hom_vanishing ?_ f⟩
  apply W.t.le_monotone (show W.A - n ≤ -W.A by omega)
  exact W.t.le_shift W.A n (W.A - n) (by omega) W.G W.G_mem_le

/-- The forward finite-thick-envelope argument also uses no generation. -/
theorem eventuallyHomZero_self_of_mem_triangEnvelope
    (W : PaperWeakApproximationData C) {G' : C}
    (hG' : (ObjectProperty.singleton W.G).triangEnvelope G') :
    EventuallyHomZero G' G' :=
  eventuallyHomZero_of_mem_triangEnvelope W.eventuallyHomZero_self hG' hG'

end Basic

section Transport

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- An object having a zero-detecting retract is zero-detecting: if the shifts of a retract `H`
of `G` detect zero objects, so do the shifts of `G`. -/
lemma isPaperGenerator_of_retract {H G : C} (r : Retract H G) (hH : IsPaperGenerator H) :
    IsPaperGenerator G := by
  intro E hE
  apply hH
  intro n f
  rw [← cancel_epi ((shiftFunctor C n).map r.r), comp_zero]
  exact hE n _

/-- A shift `G⟦m⟧` of a zero-detecting object `G` is zero-detecting. -/
lemma isPaperGenerator_shift (G : C) (m : ℤ) (hG : IsPaperGenerator G) :
    IsPaperGenerator (G⟦m⟧) := by
  intro E hE
  apply hG
  intro n f
  let e : G⟦n⟧ ≅ (G⟦m⟧)⟦n - m⟧ := (shiftFunctorAdd' C m (n - m) n (by lia)).app G
  rw [← cancel_epi e.inv, comp_zero]
  exact hE (n - m) (e.inv ≫ f)

/-- **Zero detection along a left adjoint.**  If `F ⊣ G`, `F` commutes with the shifts and `G`
reflects zero objects, then `F` sends zero-detecting objects to zero-detecting objects:
`Hom((F P)[n], A) ≅ Hom(F(P[n]), A) ≅ Hom(P[n], G A)`.  A fully faithful `G` reflects zero
objects (`IsZero.of_full_of_faithful_of_isZero`, from Mathlib). -/
lemma isPaperGenerator_leftAdjoint_obj {C' : Type*} [Category* C'] [Preadditive C']
    [HasShift C' ℤ] {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ]
    [G.PreservesZeroMorphisms] (hG : ∀ A : C', IsZero (G.obj A) → IsZero A) {P : C}
    (hP : IsPaperGenerator P) : IsPaperGenerator (F.obj P) := by
  intro A hA
  refine hG A (hP fun n f => ?_)
  have h0 := hA n (((F.commShiftIso n).app P).inv ≫ (adj.homEquiv _ _).symm f)
  have h1 : (adj.homEquiv _ _).symm f = 0 := by
    rwa [← cancel_epi ((F.commShiftIso n).app P).inv, comp_zero]
  have h2 := congrArg (adj.homEquiv _ _) h1
  rw [Equiv.apply_symm_apply] at h2
  rw [h2, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

end Transport

section RecollementGeneration

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- Lemma 4.3(2), generation part, with zero detection. The proof is the
same retract/left-adjoint transport as the original, but at no point is a
nonzero ghost excluded. -/
theorem isPaperGenerator_biprod_shift_jShriek (R : Recollement DZ D DU)
    (G' : D) (GU : DU) (m : ℤ) (hG' : IsPaperGenerator G') :
    IsPaperGenerator (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧
      IsPaperGenerator (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) := by
  have hG : IsPaperGenerator (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
    isPaperGenerator_of_retract
      (BinaryBiproduct.bicone (G'⟦m⟧) (R.jShriek.obj GU)).retract_left
      (isPaperGenerator_shift G' m hG')
  exact ⟨hG, isPaperGenerator_leftAdjoint_obj R.iStarAdj
    (IsZero.of_full_of_faithful_of_isZero R.iLower) hG⟩

/-- **Lemma 4.3(2)** (`lem:normalize2`).  Let `D_Z → D → D_U` be a recollement, `G'` a compact
generator of `D`, `G_U` a compact object of `D_U` and `m` an integer.  Then
`G = G'[m] ⊕ j_!G_U` is a compact generator of `D`, and `i^*G` is a compact generator of `D_Z`.

Source statement: $G := G^\prime[m]\oplus j_! G_U$ is a compact generator of $\mathcal{D}$,
and $i^\ast G$ is a compact generator of $\mathcal{D}_Z$.

Lean rendering: a compact generator is a compact object (`IsCompactAb`) whose shifts detect zero
objects (`IsPaperGenerator`), as in [LP26, §2.1.2].  The statement holds for every `m` and asks
nothing of `G_U` but compactness; in [LP26] `m` comes from Lemma 4.3(1) and `G_U` is a compact
generator of `D_U`. -/
@[paper LP26 "lem:normalize2"]
theorem isCompactAb_and_isPaperGenerator_biprod_shift_jShriek (R : Recollement DZ D DU)
    (G' : D) (GU : DU) (m : ℤ) (hG'c : IsCompactAb G') (hG'g : IsPaperGenerator G')
    (hGUc : IsCompactAb GU) :
    (IsCompactAb (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧ IsPaperGenerator (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
      (IsCompactAb (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
        IsPaperGenerator (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU))) := by
  obtain ⟨hgen, higen⟩ := isPaperGenerator_biprod_shift_jShriek R G' GU m hG'g
  have hc : IsCompactAb (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
    isCompactAb_biprod (isCompactAb_shift G' m hG'c) (recollement_jShriek_compact R hGUc)
  exact ⟨⟨hc, hgen⟩, recollement_iStar_compact R hc, higen⟩

end RecollementGeneration

end RelativeWeakApprox.PaperM2

#print axioms RelativeWeakApprox.PaperM2.PaperWeakApproximationData.monoBound
#print axioms RelativeWeakApprox.PaperM2.PaperWeakApproximationData.eventuallyHomZero_self
#print axioms RelativeWeakApprox.PaperM2.isPaperGenerator_of_retract
#print axioms RelativeWeakApprox.PaperM2.isPaperGenerator_shift
#print axioms RelativeWeakApprox.PaperM2.isPaperGenerator_leftAdjoint_obj
