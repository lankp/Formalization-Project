/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.AisleClosure
public import TriangulatedCategories.WeakApproximability.AisleLiftVanishing
public import TriangulatedCategories.WeakApproximability.Functoriality
public import TriangulatedCategories.WeakApproximability.GeneratorBridge
public import TriangulatedCategories.WeakApproximability.GluedAisle
public import TriangulatedCategories.WeakApproximability.LiftableClosure
public import TriangulatedCategories.WeakApproximability.PLift
public import TriangulatedCategories.WeakApproximability.Shift

/-!
# Zero-detecting generators and weak approximation data

The shifts of `G` *detect zero objects* (`IsZeroDetecting`) if an object receiving only zero maps
from all of them is zero; this is the notion of generator in weak approximation data
(`library/TriangulatedCategories/WeakApproximability/Defs.lean`).  It passes to objects with a
zero-detecting retract, to shifts and along left adjoints.  So, for a recollement `D_Z → D → D_U`, a
compact generator `G'` of `D` and a compact object `G_U` of `D_U`, the object `G = G'[m] ⊕ j_!G_U`
is a compact generator of `D`, and `i^*G` one of `D_Z` ([LP26, Lemma 4.3 (2)]).

## Main results

* `DCAG.WeakApproximability.isZeroDetecting_of_retract`: an object with a zero-detecting
  retract is zero-detecting.
* `DCAG.WeakApproximability.isZeroDetecting_shift`: a shift of a zero-detecting object is
  zero-detecting.
* `DCAG.WeakApproximability.isZeroDetecting_leftAdjoint_obj`: a left adjoint commuting with
  the shifts, whose right adjoint reflects zero objects, preserves zero detection.
* `DCAG.WeakApproximability.isZeroDetecting_biprod_shift_jShriek`: if `G'` is zero-detecting, so are
  `G'[m] ⊕ j_!G_U` and `i^*` of it.
* `DCAG.WeakApproximability.isCompactAb_and_isZeroDetecting_biprod_shift_jShriek`:
  `G'[m] ⊕ j_!G_U` is a compact generator of `D`, and `i^*` of it one of `D_Z`.

## References

* [LP26, §2.1.2, Definition 2.1, Lemma 4.3 (2)]
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u u' uZ uD uU

section Basic

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Weak approximation data at a larger bound.**  If `(G, T^{≤0}, A)` is weak approximation data
and `A ≤ A'`, then so is `(G, T^{≤0}, A')`. -/
theorem IsWeakApproximationData.mono {G : C} {t : TStructure C} {A A' : ℤ}
    (h : IsWeakApproximationData.{v} G t A) (hA : A ≤ A') : IsWeakApproximationData.{v} G t A' where
  A_pos := lt_of_lt_of_le h.A_pos hA
  G_compact := h.G_compact
  G_isZeroDetecting := h.G_isZeroDetecting
  G_mem_le := t.le_monotone hA G h.G_mem_le
  hom_vanishing := fun {Y} hY f ↦ h.hom_vanishing (t.le_monotone (by lia) Y hY) f
  exists_triangle := by
    intro F hF
    obtain ⟨E, D, f, g, k, hT, hE, hD⟩ := h.exists_triangle F hF
    exact ⟨E, D, f, g, k, hT,
      envelope_mono G (a := -A) (b := A) (a' := -A') (b' := A') (by lia) hA E hE, hD⟩

/-- The triple of weak approximation data `W` satisfies the conditions `IsWeakApproximationData` for
every larger bound, written with any `G`, `t` equal to `W`'s. -/
theorem WeakApproximationData.isWeakApproximationData_of_eq
    (W : WeakApproximationData.{v} C) {G : C} {t : TStructure C} {A : ℤ} (hG : W.G = G)
    (ht : W.t = t) (hA : W.A ≤ A) :
    IsWeakApproximationData.{v} G t A := by
  subst hG ht
  exact W.isWeakApproximationData.mono hA

/-- Weak approximation data at a larger bound (`IsWeakApproximationData.mono`). -/
def WeakApproximationData.monoBound (W : WeakApproximationData.{v} C)
    {A' : ℤ} (hA : W.A ≤ A') : WeakApproximationData.{v} C where
  G := W.G
  t := W.t
  A := A'
  isWeakApproximationData := W.isWeakApproximationData.mono hA

/-- Weak approximation data at a larger bound have the same compact generator. -/
@[simp] lemma WeakApproximationData.monoBound_G
    (W : WeakApproximationData.{v} C) {A' : ℤ} (hA : W.A ≤ A') :
    (W.monoBound hA).G = W.G := rfl

/-- Weak approximation data at a larger bound have the same `t`-structure. -/
@[simp] lemma WeakApproximationData.monoBound_t
    (W : WeakApproximationData.{v} C) {A' : ℤ} (hA : W.A ≤ A') :
    (W.monoBound hA).t = W.t := rfl

/-- The bound of the weak approximation data `W.monoBound hA`, for `hA : W.A ≤ A'`, is `A'`. -/
@[simp] lemma WeakApproximationData.monoBound_A
    (W : WeakApproximationData.{v} C) {A' : ℤ} (hA : W.A ≤ A') :
    (W.monoBound hA).A = A' := rfl

end Basic

section Transport

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- An object having a zero-detecting retract is zero-detecting: if the shifts of a retract `H`
of `G` detect zero objects, so do the shifts of `G`. -/
lemma isZeroDetecting_of_retract {H G : C} (r : Retract H G) (hH : IsZeroDetecting H) :
    IsZeroDetecting G := by
  refine isZeroDetecting_iff.mpr fun {E} hE ↦ ?_
  apply isZeroDetecting_iff.mp hH
  intro n f
  rw [← cancel_epi ((shiftFunctor C n).map r.r), comp_zero]
  exact hE n _

/-- A shift `G⟦m⟧` of a zero-detecting object `G` is zero-detecting. -/
lemma isZeroDetecting_shift (G : C) (m : ℤ) (hG : IsZeroDetecting G) :
    IsZeroDetecting (G⟦m⟧) := by
  refine isZeroDetecting_iff.mpr fun {E} hE ↦ ?_
  apply isZeroDetecting_iff.mp hG
  intro n f
  let e : G⟦n⟧ ≅ (G⟦m⟧)⟦n - m⟧ := (shiftFunctorAdd' C m (n - m) n (by lia)).app G
  rw [← cancel_epi e.inv, comp_zero]
  exact hE (n - m) (e.inv ≫ f)

/-- **Zero detection along a left adjoint.**  If `F ⊣ G`, `F` commutes with the shifts and `G`
reflects zero objects, then `F` sends zero-detecting objects to zero-detecting objects:
`Hom((F P)[n], A) ≅ Hom(F(P[n]), A) ≅ Hom(P[n], G A)`.  A fully faithful `G` reflects zero
objects (`IsZero.of_full_of_faithful_of_isZero`, from Mathlib). -/
lemma isZeroDetecting_leftAdjoint_obj {C' : Type*} [Category* C'] [Preadditive C']
    [HasShift C' ℤ] {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ]
    [G.PreservesZeroMorphisms] (hG : ∀ A : C', IsZero (G.obj A) → IsZero A) {P : C}
    (hP : IsZeroDetecting P) : IsZeroDetecting (F.obj P) := by
  refine isZeroDetecting_iff.mpr fun {A} hA ↦ ?_
  refine hG A (isZeroDetecting_iff.mp hP fun n f ↦ ?_)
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

/-- **The normalized generator detects zero objects** ([LP26, Lemma 4.3 (2)]): if `G'` is a
generator of `D`, then `G = G'[m] ⊕ j_!G_U` is a generator of `D` and `i^*G` is a generator of
`D_Z`, for every `G_U` and `m`. -/
theorem isZeroDetecting_biprod_shift_jShriek (R : Recollement DZ D DU)
    (G' : D) (GU : DU) (m : ℤ) (hG' : IsZeroDetecting G') :
    IsZeroDetecting (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧
      IsZeroDetecting (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) := by
  have hG : IsZeroDetecting (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
    isZeroDetecting_of_retract
      (BinaryBiproduct.bicone (G'⟦m⟧) (R.jShriek.obj GU)).retract_left
      (isZeroDetecting_shift G' m hG')
  exact ⟨hG, isZeroDetecting_leftAdjoint_obj R.iStarAdj
    (IsZero.of_full_of_faithful_of_isZero R.iLower) hG⟩

/-- **Lemma 4.3(2)** (`lem:normalize2`).  Let `D_Z → D → D_U` be a recollement, `G'` a compact
generator of `D`, `G_U` a compact object of `D_U` and `m` an integer.  Then
`G = G'[m] ⊕ j_!G_U` is a compact generator of `D`, and `i^*G` is a compact generator of `D_Z`.

Source statement: Assume \Cref{setup:recollement} where $\mathcal{D}_U$ is weakly approximable with
compact generator $G_U$. Suppose $G^\prime$ is a compact generator for $\mathcal{D}$ which satisfies
$\operatorname{Hom}(G^\prime,G^\prime[n])=0$ for $n\gg 0$. Denote by $\mathcal{D}_U^{\leq 0}$ the
aisle compactly generated by $G_U$. [...] $G := G^\prime[m]\oplus j_! G_U$ is a compact generator of
$\mathcal{D}$, and $i^\ast G$ is a compact generator of $\mathcal{D}_Z$.

Lean rendering: a compact generator is a compact object (`IsCompactAb`) whose shifts detect zero
objects (`IsZeroDetecting`).  The statement holds for every `m` and asks nothing of `G_U` but
compactness; in the source `j^*G' ∈ D_U^{≤m}` and `G_U` is a compact generator of `D_U`. -/
@[paper LP26 "lem:normalize2"]
theorem isCompactAb_and_isZeroDetecting_biprod_shift_jShriek (R : Recollement DZ D DU)
    (G' : D) (GU : DU) (m : ℤ) (hG'c : IsCompactAb.{v} G') (hG'g : IsZeroDetecting G')
    (hGUc : IsCompactAb.{v} GU) :
    (IsCompactAb.{v} (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧ IsZeroDetecting (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
      (IsCompactAb.{v} (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
        IsZeroDetecting (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU))) := by
  obtain ⟨hgen, higen⟩ := isZeroDetecting_biprod_shift_jShriek R G' GU m hG'g
  have hc : IsCompactAb.{v} (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
    isCompactAb_biprod (isCompactAb_shift G' m hG'c) (recollement_jShriek_compact R hGUc)
  exact ⟨⟨hc, hgen⟩, recollement_iStar_compact R hc, higen⟩

end RecollementGeneration

end DCAG.WeakApproximability
