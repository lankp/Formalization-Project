/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Generation.CompactObjects
public import TriangulatedCategories.WeakApproximability.GeneratorBridge
import TriangulatedCategories.Basic
import TriangulatedCategories.WeakApproximability.Characterizations

/-!
# The localizing closure and zero detection

For a full subcategory `S` of a triangulated category, `localizingClosure S` is the smallest
localizing subcategory containing `S` (GL26's `⟨S⟩‾`, [GL26, §2.1]).  An object `G` with `⟨G⟩‾ = C`
detects zero objects through its shifts: for fixed `E`, the objects `A` with `Hom(A, E⟦n⟧) = 0` for
all `n` form a localizing subcategory.  This is one direction of [GL26, Lemma 2.4]; it needs neither
compactness nor coproducts.  The lemma itself is
`CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb`
(`library/TriangulatedCategories/Generation/ClassicalGenerators.lean`).

## Main definitions

* `DCAG.CategoricalPreliminaries.ObjectProperty.localizingClosure`: the localizing closure
  (defined in `library/TriangulatedCategories/Defs.lean`).

## Main results

* `ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top`: `P` generates by shifts,
  cones and small coproducts if and only if its localizing closure is everything.
* `DCAG.CategoricalPreliminaries.isZeroDetecting_of_isLocalizingGenerator`: [GL26, Lemma
  2.4], direction `⟨G⟩‾ = C ⇒ G` detects zero.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Limits Pretriangulated ZeroObject DCAG.WeakApproximability

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ObjectProperty

variable (P : CategoryTheory.ObjectProperty C)

/-- A class `P` of objects is contained in its localizing closure. -/
lemma le_localizingClosure : P ≤ localizingClosure.{w} P :=
  fun _ hX ↦ localizingClosure_iff.2 fun _ _ _ _ hPQ ↦ hPQ _ hX

/-- `localizingClosure P` lies in every localizing property containing `P`. -/
lemma localizingClosure_le (Q : CategoryTheory.ObjectProperty C) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [∀ (J : Type w), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hPQ : P ≤ Q) : localizingClosure.{w} P ≤ Q :=
  fun _ hX ↦ localizingClosure_iff.1 hX Q inferInstance inferInstance (fun _ ↦ inferInstance) hPQ

instance : (localizingClosure.{w} P).IsClosedUnderIsomorphisms where
  of_iso e hX := localizingClosure_iff.2 fun Q hQ hQiso hQcolim hPQ ↦
    Q.prop_of_iso e (localizingClosure_iff.1 hX Q hQ hQiso hQcolim hPQ)

instance (J : Type w) : (localizingClosure.{w} P).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    exact localizingClosure_iff.2 fun Q hQ hQiso hQcolim hPQ ↦ Q.prop_of_isColimit h.isColimit
      fun j ↦ localizingClosure_iff.1 (h.prop_diag_obj j) Q hQ hQiso hQcolim hPQ

instance : (localizingClosure.{w} P).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, localizingClosure_iff.2 fun Q hQ hQiso _ _ ↦ by
    obtain ⟨Z, hZ, hQZ⟩ := hQ.exists_zero
    exact Q.prop_of_iso (hZ.iso (isZero_zero C)) hQZ⟩
  isStableUnderShiftBy n := ⟨fun X hX ↦ localizingClosure_iff.2
    fun Q hQ hQiso hQcolim hPQ ↦
      Q.le_shift n X (localizingClosure_iff.1 hX Q hQ hQiso hQcolim hPQ)⟩
  ext₂' T hT h₁ h₃ := ⟨T.obj₂, localizingClosure_iff.2 fun Q hQ hQiso hQcolim hPQ ↦ by
    have h := Q.ext_of_isTriangulatedClosed₂' T hT
      (localizingClosure_iff.1 h₁ Q hQ hQiso hQcolim hPQ)
      (localizingClosure_iff.1 h₃ Q hQ hQiso hQcolim hPQ)
    rwa [Q.isoClosure_eq_self] at h, ⟨Iso.refl _⟩⟩

/-- `P` generates by shifts, cones and `w`-small coproducts (`⟨P⟩‾ = T`, in the
universal-property form `IsLocalizingGenerator`) if and
only if its localizing closure is everything. -/
lemma isLocalizingGenerator_iff_localizingClosure_eq_top :
    IsLocalizingGenerator.{w} P ↔ localizingClosure.{w} P = ⊤ := by
  constructor
  · intro h
    ext X
    simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
    exact localizingClosure_iff.2 fun Q hQ hQiso hQcolim hPQ ↦
      isLocalizingGenerator_iff.1 h Q hQ hQiso hQcolim hPQ X
  · refine fun h ↦ isLocalizingGenerator_iff.2 fun Q hQ hQiso hQcolim hPQ X ↦ ?_
    have hX : localizingClosure.{w} P X := by rw [h]; trivial
    exact localizingClosure_iff.1 hX Q hQ hQiso hQcolim hPQ

end ObjectProperty

/-- **Lemma 2.4** (`lem:localizing_iff_cpt_gen`), direction `⟨G⟩‾ = T ⇒ G compactly
generates`: if `G` generates by shifts, cones and `w`-small coproducts, then `G`
detects zero objects through its shifts.  No compactness, coproducts or compact
generation is needed.  Reduced to `IsLocalizingGenerator.isZero_of_rightOrthogonal` for the shift
closure of `G`. -/
theorem isZeroDetecting_of_isLocalizingGenerator {G : C}
    (hL : ObjectProperty.IsLocalizingGenerator.{w} (ObjectProperty.singleton G)) :
    IsZeroDetecting G := by
  refine isZeroDetecting_iff.2 fun {E} hE ↦ ?_
  have hL' : ObjectProperty.IsLocalizingGenerator.{w}
      ((ObjectProperty.singleton G).shiftClosure ℤ) :=
    hL.mono ((ObjectProperty.singleton G).le_shiftClosure (A := ℤ))
  exact hL'.isZero_of_rightOrthogonal ((rightOrthogonal_shiftClosure_singleton_iff G E).2 hE)

end DCAG.CategoricalPreliminaries
