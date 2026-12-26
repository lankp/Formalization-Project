/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.GluedNormalization
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Zero detection versus separation (Section 2.1.2)

The library's `IsGenerator G` is separation by the strictly full shift class of `G`.  LP26's
formulation is *zero detection*: an object receiving only zero maps from the shifts of `G` is zero.
The two are not equivalent, and this file determines the exact relation.

* `IsZeroDetecting G` (LP26's condition) is equivalent to zero detection by the whole shift class
  (`IsShiftClassZeroDetector`).
* `IsGenerator G` is equivalent to `SeparatesMorphismsFromShifts G`, i.e. to
  separation using only the displayed shifts as sources, and to the absence of
  nonzero *ghosts* `f` with `a ≫ f = 0` for every `a` out of a shift of `G`.
* Zero detection does not imply separation: separation would have to exclude every
  nonzero ghost (`isGenerator_iff_no_isGhostFromShifts`), and zero detection only covers
  the case where all maps into the target vanish.

## Main definitions

* `FourierMukai.WeakApproximability.IsShiftClassZeroDetector`: Zero detection using every object of
  the strictly full shift-class of `G`.
* `FourierMukai.WeakApproximability.SeparatesMorphismsFromShifts`: The direct morphism-separation
  form of the shift-class in Section 2.1.2. A nonzero morphism satisfying the premise is a ghost for
  the shifts of `G`.
* `FourierMukai.WeakApproximability.IsGhostFromShifts`: A nonzero ghost for the shifts of `G`, in
  the terminology relevant to the bridge in Section 2.1.2: all composites from shifts of `G` vanish.

## Main results

* `FourierMukai.WeakApproximability.rightOrthogonal_shiftClosure_singleton_iff`: Section 2.1.2:
  LP26's zero-detection condition is equivalent to orthogonality to the whole strictly full
  shift-class.
* `FourierMukai.WeakApproximability.isZeroDetecting_iff_isShiftClassZeroDetector`: Section 2.1.2:
  zero detection by the displayed shifts of `G` and zero detection by its whole strictly full
  shift-class are equivalent.
* `FourierMukai.WeakApproximability.isGenerator_iff_separatesMorphismsFromShifts`: Section 2.1.2:
  separation by maps from a strictly full shift-class is equivalent to separation by maps from its
  displayed representatives.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Zero detection using every object of the strictly full shift-class of `G`.
The hypothesis is literally membership in the right orthogonal of that class,
so it quantifies over all maps out of all objects isomorphic to a shift of `G`.
This is the whole-shift-class form of **Section 2.1.2**. -/
def IsShiftClassZeroDetector (G : C) : Prop :=
  ∀ {E : C}, ((ObjectProperty.singleton G).shiftClosure ℤ).rightOrthogonal E →
    IsZero E

/-- The direct morphism-separation form of the shift-class in **Section
2.1.2**.  A nonzero morphism satisfying the premise is a ghost for the shifts
of `G`; consequently this condition is exactly what zero detection alone does
not address. -/
def SeparatesMorphismsFromShifts (G : C) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y),
    (∀ n : ℤ, ∀ a : G⟦n⟧ ⟶ X, a ≫ f = 0) → f = 0

/-- A nonzero ghost for the shifts of `G`, in the terminology relevant to the
bridge in **Section 2.1.2**: all composites from shifts of `G` vanish, but the
morphism itself does not. -/
def IsGhostFromShifts (G : C) {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≠ 0 ∧ ∀ n : ℤ, ∀ a : G⟦n⟧ ⟶ X, a ≫ f = 0

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- **Section 2.1.2:** LP26's zero-detection condition is equivalent to orthogonality to the whole
strictly full shift-class.  The only step is transport along the isomorphism witnessing membership
in `shiftClosure`; no triangulated argument is needed. -/
theorem rightOrthogonal_shiftClosure_singleton_iff (G E : C) :
    ((ObjectProperty.singleton G).shiftClosure ℤ).rightOrthogonal E ↔
      ∀ n : ℤ, ∀ f : G⟦n⟧ ⟶ E, f = 0 := by
  constructor
  · intro h n f
    exact h f ⟨G, n, Iso.refl _, by simp⟩
  · intro h X f hX
    obtain ⟨A, n, e, hA⟩ := hX
    obtain rfl : G = A := (ObjectProperty.singleton_iff _ _).1 hA
    rw [← cancel_epi e.inv, comp_zero]
    exact h n (e.inv ≫ f)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- **Section 2.1.2:** zero detection by the displayed shifts of `G` and zero
detection by its whole strictly full shift-class are equivalent. -/
theorem isZeroDetecting_iff_isShiftClassZeroDetector (G : C) :
    IsZeroDetecting G ↔ IsShiftClassZeroDetector G := by
  constructor
  · intro hG E hE
    exact hG ((rightOrthogonal_shiftClosure_singleton_iff G E).1 hE)
  · intro hG E hE
    exact hG ((rightOrthogonal_shiftClosure_singleton_iff G E).2 hE)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- **Section 2.1.2:** separation by maps from a strictly full shift-class is
equivalent to separation by maps from its displayed representatives. -/
theorem isGenerator_iff_separatesMorphismsFromShifts (G : C) :
    IsGenerator G ↔ SeparatesMorphismsFromShifts G := by
  rw [IsGenerator, Preadditive.isSeparating_iff]
  constructor
  · intro h X Y f hf
    apply h f
    intro Z hZ a
    obtain ⟨A, n, e, hA⟩ := hZ
    obtain rfl : G = A := (ObjectProperty.singleton_iff _ _).1 hA
    rw [← cancel_epi e.inv, comp_zero]
    simpa only [Category.assoc] using hf n (e.inv ≫ a)
  · intro h X Y f hf
    apply h f
    intro n a
    exact hf (G⟦n⟧) ⟨G, n, Iso.refl _, by simp⟩ a

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A concrete obstruction to upgrading LP26's condition in **Section 2.1.2** to `IsGenerator`: any
nonzero ghost from the shifts refutes separation. -/
theorem not_isGenerator_of_isGhostFromShifts {G X Y : C} {f : X ⟶ Y}
    (hf : IsGhostFromShifts G f) : ¬ IsGenerator G := by
  intro hG
  exact hf.1 ((isGenerator_iff_separatesMorphismsFromShifts G).1 hG f hf.2)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A ghost-free formulation of `IsGenerator`, sharpening the comparison with
zero detection in **Section 2.1.2**. -/
theorem isGenerator_iff_no_isGhostFromShifts (G : C) :
    IsGenerator G ↔ ∀ {X Y : C} (f : X ⟶ Y), ¬ IsGhostFromShifts G f := by
  constructor
  · intro hG X Y f hf
    exact not_isGenerator_of_isGhostFromShifts hf hG
  · intro h
    apply (isGenerator_iff_separatesMorphismsFromShifts G).2
    intro X Y f hf
    by_contra hf0
    exact h f ⟨hf0, hf⟩

end FourierMukai.WeakApproximability

#print axioms FourierMukai.WeakApproximability.rightOrthogonal_shiftClosure_singleton_iff
#print axioms FourierMukai.WeakApproximability.isZeroDetecting_iff_isShiftClassZeroDetector
#print axioms FourierMukai.WeakApproximability.isGenerator_iff_separatesMorphismsFromShifts
#print axioms FourierMukai.WeakApproximability.isGenerator_iff_no_isGhostFromShifts
