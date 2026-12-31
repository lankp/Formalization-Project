/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FibreProduct/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.Tags.StacksAttribute

/-!
# Localization of a cartesian square of rings

A cartesian square of commutative rings stays cartesian when its rings are localized at an element
of the fibre product and at its images.

## Main results

* `RingFibreProduct.isPullback_localization_away`: this statement in `CommRingCat`.

## References

* [Stacks Project, Tag 01Z8](https://stacks.math.columbia.edu/tag/01Z8)
-/

public section

open CategoryTheory Limits

universe u

namespace RingFibreProduct

/-- A square of rings is cartesian if it is one of sets. -/
private theorem commRing_isPullback_of_types
    {P X Y Z : CommRingCat} {fst : P ⟶ X} {snd : P ⟶ Y}
    {right : X ⟶ Z} {bottom : Y ⟶ Z}
    (hType : IsPullback ((forget CommRingCat).map fst) ((forget CommRingCat).map snd)
      ((forget CommRingCat).map right) ((forget CommRingCat).map bottom)) :
    IsPullback fst snd right bottom :=
  have : ReflectsLimit (cospan right bottom) (forget CommRingCat) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  hType.of_map (forget CommRingCat) ((forget CommRingCat).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hType.w]))

section

variable {R R' B B' Rₗ R'ₗ Bₗ B'ₗ : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
  [CommRing Rₗ] [CommRing R'ₗ] [CommRing Bₗ] [CommRing B'ₗ] [Algebra R Rₗ] [Algebra R' R'ₗ]
  [Algebra B Bₗ] [Algebra B' B'ₗ] {πB : B' →+* B} {πR' : B' →+* R'} {s : B →+* R} {t : R' →+* R}
  {pB : B'ₗ →+* Bₗ} {pR' : B'ₗ →+* R'ₗ} {sₗ : Bₗ →+* Rₗ} {tₗ : R'ₗ →+* Rₗ} (h : B')
  [IsLocalization.Away h B'ₗ] [IsLocalization.Away (πB h) Bₗ] [IsLocalization.Away (πR' h) R'ₗ]
  (hpB : ∀ x, pB (algebraMap B' B'ₗ x) = algebraMap B Bₗ (πB x))
  (hpR' : ∀ x, pR' (algebraMap B' B'ₗ x) = algebraMap R' R'ₗ (πR' x))

include h hpB hpR'

/-- If an element of `B'` is determined by its images in `B` and `R'`, then so is an element of the
localization. -/
private lemma eq_zero_of_localization (hinj : ∀ x, πB x = 0 → πR' x = 0 → x = 0)
    (x : B'ₗ) (hB : pB x = 0) (hR' : pR' x = 0) : x = 0 := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h x
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (S := Bₗ) (πB h) (a := πB a) (b := 0)
    (by simp [← hpB, ← ha, hB])
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (S := R'ₗ) (πR' h) (a := πR' a) (b := 0)
    (by simp [← hpR', ← ha, hR'])
  have h₀ : h ^ (k + l) * a = 0 := hinj _
    (by rw [add_comm, pow_add, mul_assoc]; simp [hk]) (by rw [pow_add, mul_assoc]; simp [hl])
  have hu := IsLocalization.Away.algebraMap_isUnit (S := B'ₗ) h
  rw [← (hu.pow n).mul_left_eq_zero, ha, ← (hu.pow (k + l)).mul_right_eq_zero, ← map_pow,
    ← map_mul, h₀, map_zero]

/-- If two elements of `B` and `R'` with one image in `R` come from an element of `B'`, the same
holds for the localizations. -/
private lemma exists_of_localization [IsLocalization.Away (s (πB h)) Rₗ]
    (hs : ∀ x, sₗ (algebraMap B Bₗ x) = algebraMap R Rₗ (s x))
    (ht : ∀ x, tₗ (algebraMap R' R'ₗ x) = algebraMap R Rₗ (t x)) (hst : s (πB h) = t (πR' h))
    (hsurj : ∀ b r, s b = t r → ∃ x, πB x = b ∧ πR' x = r)
    (b : Bₗ) (r : R'ₗ) (hbr : sₗ b = tₗ r) : ∃ x, pB x = b ∧ pR' x = r := by
  obtain ⟨n, b₀, hb⟩ := IsLocalization.Away.surj (πB h) b
  obtain ⟨m, r₀, hr⟩ := IsLocalization.Away.surj (πR' h) r
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (S := Rₗ) (s (πB h))
    (a := s (b₀ * πB h ^ m)) (b := t (r₀ * πR' h ^ n)) (by
      simp only [← hs, ← ht, map_mul, map_pow, ← hb, ← hr]
      simp only [hs, ht, hbr, hst]
      ring)
  obtain ⟨c, hcb, hcr⟩ := hsurj (πB h ^ l * (b₀ * πB h ^ m)) (πR' h ^ l * (r₀ * πR' h ^ n))
    (by simpa only [map_mul, map_pow, ← hst] using hl)
  obtain ⟨v, hv⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B'ₗ) h).exists_right_inv
  have hvB : algebraMap B Bₗ (πB h) * pB v = 1 := by rw [← hpB, ← map_mul, hv, map_one]
  have hvR : algebraMap R' R'ₗ (πR' h) * pR' v = 1 := by rw [← hpR', ← map_mul, hv, map_one]
  refine ⟨algebraMap B' B'ₗ c * v ^ (l + n + m), ?_, ?_⟩
  · rw [map_mul, hpB, hcb, map_pow, map_mul, map_mul, ← hb, map_pow, map_pow]
    linear_combination b * congrArg (· ^ (l + n + m)) hvB
  · rw [map_mul, hpR', hcr, map_pow, map_mul, map_mul, ← hr, map_pow, map_pow]
    linear_combination r * congrArg (· ^ (l + n + m)) hvR

end

/-- Let `B' = B ×_R R'` be a fibre product of commutative rings along `s : B → R` and
`t : R' → R`, and let `h ∈ B'` map to `g ∈ B` and `f ∈ R'`, with `s g = t f`. Then the square
of localizations `B'_h → B_g`, `B'_h → R'_f`, `B_g → R_{s g}`, `R'_f → R_{s g}` is again a
pullback, that is, `B'_h ≅ B_g ×_{R_{s g}} R'_f`. -/
@[stacks 01Z8]
theorem isPullback_localization_away
    {R R' B B' : Type u}
    [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
    (s : B →+* R) (t : R' →+* R)
    (πB : B' →+* B) (πR' : B' →+* R')
    (hPB : IsPullback (CommRingCat.ofHom πB) (CommRingCat.ofHom πR')
      (CommRingCat.ofHom s) (CommRingCat.ofHom t))
    (h : B') (g : B) (f : R')
    (hB : πB h = g) (hR' : πR' h = f) (hcompat : s g = t f) :
    IsPullback
      (CommRingCat.ofHom
        (Localization.awayLift ((algebraMap B (Localization.Away g)).comp πB) h (by
          rw [RingHom.comp_apply, hB]
          exact IsLocalization.Away.algebraMap_isUnit g)))
      (CommRingCat.ofHom
        (Localization.awayLift ((algebraMap R' (Localization.Away f)).comp πR') h (by
          rw [RingHom.comp_apply, hR']
          exact IsLocalization.Away.algebraMap_isUnit f)))
      (CommRingCat.ofHom (Localization.awayMap s g))
      (CommRingCat.ofHom
        (Localization.awayLift ((algebraMap R (Localization.Away (s g))).comp t) f (by
          rw [RingHom.comp_apply, ← hcompat]
          exact IsLocalization.Away.algebraMap_isUnit (s g)))) := by
  have hw := ConcreteCategory.congr_hom hPB.w
  have hP := hPB.map (forget CommRingCat)
  subst hB hR'
  let pB : Localization.Away h →+* Localization.Away (πB h) := Localization.awayLift
    ((algebraMap B _).comp πB) h (IsLocalization.Away.algebraMap_isUnit (πB h))
  let pR' : Localization.Away h →+* Localization.Away (πR' h) := Localization.awayLift
    ((algebraMap R' _).comp πR') h (IsLocalization.Away.algebraMap_isUnit (πR' h))
  have hpB (x) : pB (algebraMap _ _ x) = algebraMap _ _ (πB x) := IsLocalization.Away.lift_eq _ _ x
  have hpR' (x) : pR' (algebraMap _ _ x) = algebraMap _ _ (πR' x) :=
    IsLocalization.Away.lift_eq _ _ x
  have hs (x) : Localization.awayMap s (πB h) (algebraMap _ _ x) = algebraMap _ _ (s x) := by
    simp [Localization.awayMap, IsLocalization.Away.map]
  let tₗ : Localization.Away (πR' h) →+* Localization.Away (s (πB h)) := Localization.awayLift
    ((algebraMap R _).comp t) (πR' h) (by
      rw [RingHom.comp_apply, ← hcompat]
      exact IsLocalization.Away.algebraMap_isUnit (s (πB h)))
  have ht (x) : tₗ (algebraMap _ _ x) = algebraMap _ _ (t x) := IsLocalization.Away.lift_eq _ _ x
  refine commRing_isPullback_of_types ((Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy ↦ ?_,
    exists_of_localization h hpB hpR' hs ht hcompat fun b r ↦ Types.exists_of_isPullback hP b r⟩)
  · refine congrArg (fun f ↦ (forget CommRingCat).map (CommRingCat.ofHom f)) (?_ :
      (Localization.awayMap s (πB h)).comp pB = tₗ.comp pR')
    refine IsLocalization.ringHom_ext (.powers h) (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, hpB, hpR', hs, ht]
    exact congrArg (algebraMap R _) (hw x)
  · refine sub_eq_zero.mp (eq_zero_of_localization h hpB hpR' (fun z h₁ h₂ ↦
      Types.ext_of_isPullback hP (h₁.trans (map_zero πB).symm) (h₂.trans (map_zero πR').symm)) _
        ?_ ?_)
    · exact (map_sub pB x y).trans (sub_eq_zero.mpr hxy.1)
    · exact (map_sub pR' x y).trans (sub_eq_zero.mpr hxy.2)

end RingFibreProduct
