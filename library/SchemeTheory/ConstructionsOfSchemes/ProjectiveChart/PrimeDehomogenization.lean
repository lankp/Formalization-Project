/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Dehomogenization

import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.PolyChart
import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.HypersurfaceSmooth

/-!
# Dehomogenizations of prime homogeneous polynomials

An integral hypersurface of projective space is integral on each coordinate chart which it meets:
if a homogeneous polynomial is prime and is not divisible by the variable $T_i$, then the polynomial
obtained by the substitution $T_i = 1$ is prime.

## Main results

* `DCAG.ProjectiveChart.prime_dehomCoeff`.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)

## Tags

homogeneous polynomial, dehomogenization, projective hypersurface
-/

public section

open MvPolynomial

namespace DCAG.ProjectiveChart

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A prime element which does not divide `x` stays prime after `x` is inverted. -/
private theorem prime_algebraMap_away {S : Type*} [CommRing S] [IsDomain S] {x f : S} (hx : x ≠ 0)
    (hf : Prime f) (h : ¬ f ∣ x) : Prime (algebraMap S (Localization.Away x) f) := by
  have hinj : Function.Injective (algebraMap S (Localization.Away x)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  refine (Ideal.span_singleton_prime ((map_ne_zero_iff _ hinj).2 hf.ne_zero)).1 ?_
  rw [← Set.image_singleton, ← Ideal.map_span]
  refine IsLocalization.isPrime_of_isPrime_disjoint (.powers x) (Localization.Away x) _
    ((Ideal.span_singleton_prime hf.ne_zero).2 hf) (Set.disjoint_left.2 ?_)
  rintro _ ⟨m, rfl⟩ hm
  exact h (hf.dvd_of_dvd_pow (Ideal.mem_span_singleton.1 hm))

/-- The homomorphism that sends the variables of the chart to the quotients of the homogeneous
coordinates by `X i` sends the dehomogenization of a form of degree `d` to its quotient by the power
`d` of `X i`. -/
private theorem aeval_dehomCoeff (i : Fin (n + 1)) {d : ℕ} {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F.IsHomogeneous d) {u : Localization.Away (X i : MvPolynomial (Fin (n + 1)) R)}
    (hu : algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X i) * u = 1) :
    aeval (R := R) (fun a ↦ algebraMap (MvPolynomial (Fin (n + 1)) R) _ (X (i.succAbove a)) * u)
      (dehomCoeff R i F) = u ^ d * algebraMap _ _ F := by
  let S := MvPolynomial (Fin (n + 1)) R
  let L := Localization.Away (X i : S)
  have h1 : aeval (R := R) (fun a ↦ algebraMap S L (X (i.succAbove a)) * u) (dehomCoeff R i F) =
      aeval (fun a ↦ algebraMap S L (X a) * u) F := by
    rw [dehomCoeff_eq_aeval, ← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    obtain rfl | ⟨b, rfl⟩ := Fin.eq_self_or_eq_succAbove i a
    · simp [S, L, hu]
    · simp
  have h2 : algebraMap S L F = aeval (fun a ↦ algebraMap S L (X a)) F := by
    refine AlgHom.congr_fun (φ₁ := IsScalarTower.toAlgHom R S L) (MvPolynomial.algHom_ext ?_) F
    exact fun a ↦ (aeval_X (fun a ↦ algebraMap S L (X a)) a).symm
  rw [h1, h2]
  simp_rw [mul_comm _ u]
  exact DCAG.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous _ _ u hF

/-- **The dehomogenization of a prime homogeneous polynomial is prime**, if the variable which is
set to one is not divisible by the polynomial. -/
theorem prime_dehomCoeff [IsDomain R] (i : Fin (n + 1)) {d : ℕ} {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F.IsHomogeneous d) (hp : Prime F) (hX : ¬ F ∣ X i) : Prime (dehomCoeff R i F) := by
  let S := MvPolynomial (Fin (n + 1)) R
  let L := Localization.Away (X i : S)
  let u : L := IsLocalization.Away.invSelf (X i : S)
  have hu : algebraMap S L (X i) * u = 1 := IsLocalization.Away.mul_invSelf (X i : S)
  let φ : MvPolynomial (Fin n) R →ₐ[R] L := aeval fun a ↦ algebraMap S L (X (i.succAbove a)) * u
  let ρ : L →+* MvPolynomial (Fin n) R :=
    IsLocalization.Away.lift (X i : S) (g := dehomCoeff R i)
    (by simp [dehomCoeff_X_self])
  have hρι (G : S) : ρ (algebraMap S L G) = dehomCoeff R i G := IsLocalization.Away.lift_eq _ _ _
  have hρu : ρ u = 1 := by
    simpa [hρι, dehomCoeff_X_self] using congrArg ρ hu
  have hρφ (G) : ρ (φ G) = G := by
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (f := ρ.comp φ.toRingHom)
      (g := RingHom.id _) (fun r ↦ ?_) fun a ↦ ?_) G
    · have : φ (C r) = algebraMap S L (C r) := (φ.commutes r).trans rfl
      simp [this, hρι, dehomCoeff_eq_aeval]
    · simp [φ, hρι, hρu, dehomCoeff_X_succAbove]
  have hφF : φ (dehomCoeff R i F) = u ^ d * algebraMap S L F := aeval_dehomCoeff i hF hu
  have hun : IsUnit (u ^ d) := (IsUnit.of_mul_eq_one_right _ hu).pow d
  have key (G) : dehomCoeff R i F ∣ G ↔ algebraMap S L F ∣ φ G := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (dvd_mul_left _ _).trans (hφF ▸ map_dvd φ h)
    · simpa [hρι, hρφ] using map_dvd ρ h
  have hιF : Prime (algebraMap S L F) := prime_algebraMap_away (X_ne_zero i) hp hX
  refine ⟨fun h ↦ hιF.ne_zero ?_, fun h ↦ hιF.not_isUnit ?_, fun a b h ↦ ?_⟩
  · rwa [h, map_zero, eq_comm, hun.mul_right_eq_zero] at hφF
  · exact isUnit_of_mul_isUnit_right (hφF ▸ h.map φ)
  · simp only [key, map_mul] at h ⊢
    exact hιF.dvd_or_dvd h

end DCAG.ProjectiveChart
