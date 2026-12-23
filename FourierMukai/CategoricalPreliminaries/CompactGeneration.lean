/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.CategoricalPreliminaries.CompactObjects
import FourierMukai.WeakApproximability.GeneratorBridge

/-!
# The localizing closure and zero detection

For a full subcategory `S` of a triangulated category, `localizingClosure S` is the smallest
localizing subcategory containing `S` (the paper's `⟨S⟩‾`, [GL26, §2.1]).  An object `G` with
`⟨G⟩‾ = C` detects zero objects through its shifts: for fixed `E`, the objects `A` with
`Hom(A, E⟦n⟧) = 0` for all `n` form a localizing subcategory.  This is one direction of
[GL26, Lemma 2.4]; it needs neither compactness nor coproducts.  The lemma itself is
`Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb`
(`FourierMukai/CategoricalPreliminaries/Discharge.lean`).

## Main definitions

* `RelativeFM.ObjectProperty.localizingClosure`: the localizing closure.

## Main results

* `RelativeFM.ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top`: `P` generates by
  shifts, cones and small coproducts if and only if its localizing closure is everything.
* `RelativeFM.isPaperGenerator_of_isLocalizingGenerator`: [GL26, Lemma 2.4], direction
  `⟨G⟩‾ = C ⇒ G` detects zero.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory Limits Pretriangulated RelativeWeakApprox ZeroObject

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ObjectProperty

/-- The paper's `⟨S⟩‾` (Section 2.1): the intersection of all triangulated,
isomorphism-closed properties closed under `w`-small coproducts that contain `P`.
By `le_localizingClosure` and the instances below it is the smallest localizing
subcategory containing `P`. -/
def localizingClosure (P : CategoryTheory.ObjectProperty C) :
    CategoryTheory.ObjectProperty C := fun X =>
  ∀ (Q : CategoryTheory.ObjectProperty C), Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
    (∀ (J : Type w), Q.IsClosedUnderColimitsOfShape (Discrete J)) → P ≤ Q → Q X

variable (P : CategoryTheory.ObjectProperty C)

lemma le_localizingClosure : P ≤ localizingClosure.{w} P :=
  fun _ hX _ _ _ _ hPQ => hPQ _ hX

/-- `localizingClosure P` lies in every localizing property containing `P`. -/
lemma localizingClosure_le (Q : CategoryTheory.ObjectProperty C) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [∀ (J : Type w), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hPQ : P ≤ Q) : localizingClosure.{w} P ≤ Q :=
  fun _ hX => hX Q inferInstance inferInstance (fun _ => inferInstance) hPQ

instance : (localizingClosure.{w} P).IsClosedUnderIsomorphisms where
  of_iso e hX Q hQ hQiso hQcolim hPQ := Q.prop_of_iso e (hX Q hQ hQiso hQcolim hPQ)

instance (J : Type w) : (localizingClosure.{w} P).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩ Q hQ hQiso hQcolim hPQ
    exact Q.prop_of_isColimit h.isColimit (fun j => h.prop_diag_obj j Q hQ hQiso hQcolim hPQ)

instance : (localizingClosure.{w} P).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun Q hQ hQiso _ _ => by
    obtain ⟨Z, hZ, hQZ⟩ := hQ.exists_zero
    exact Q.prop_of_iso (hZ.iso (isZero_zero C)) hQZ⟩
  isStableUnderShiftBy n := ⟨fun X hX Q hQ hQiso hQcolim hPQ =>
    Q.le_shift n X (hX Q hQ hQiso hQcolim hPQ)⟩
  ext₂' T hT h₁ h₃ := ⟨T.obj₂, fun Q hQ hQiso hQcolim hPQ => by
    have h := Q.ext_of_isTriangulatedClosed₂' T hT (h₁ Q hQ hQiso hQcolim hPQ)
      (h₃ Q hQ hQiso hQcolim hPQ)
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
    exact fun Q hQ hQiso hQcolim hPQ => h Q hQ hQiso hQcolim hPQ X
  · intro h Q hQ hQiso hQcolim hPQ X
    have hX : localizingClosure.{w} P X := by rw [h]; trivial
    exact hX Q hQ hQiso hQcolim hPQ

end ObjectProperty

open ObjectProperty in
/-- **Lemma 2.4** (`lem:localizing_iff_cpt_gen`), direction `⟨G⟩‾ = T ⇒ G compactly
generates`: if `G` generates by shifts, cones and `w`-small coproducts, then `G`
detects zero objects through its shifts.  No compactness, coproducts or compact
generation is needed.  Reduced to `IsLocalizingGenerator.isZero_of_rightOrthogonal` for the shift
closure of `G`. -/
theorem isPaperGenerator_of_isLocalizingGenerator {G : C}
    (hL : ObjectProperty.IsLocalizingGenerator.{w} (ObjectProperty.singleton G)) :
    IsPaperGenerator G := by
  intro E hE
  have hL' : ObjectProperty.IsLocalizingGenerator.{w}
      ((ObjectProperty.singleton G).shiftClosure ℤ) :=
    hL.mono ((ObjectProperty.singleton G).le_shiftClosure (A := ℤ))
  exact hL'.isZero_of_rightOrthogonal ((rightOrthogonal_shiftClosure_singleton_iff G E).2 hE)

end RelativeFM
