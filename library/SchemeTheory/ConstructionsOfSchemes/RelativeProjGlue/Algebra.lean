/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGlue/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayDirectLimit
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Local

/-!
# Degree-zero localizations of a graded localization

Let `ψ : 𝒜 →+*ᵍ ℬ` exhibit `B` as the localization of `A` at an element `s` of degree `0`. Then for
every homogeneous `f : A` the map `A⁰_f → B⁰_{ψ f}` exhibits `B⁰_{ψ f}` as the localization of
`A⁰_f` at `s / 1`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjGlue.isUnit_of_isUnit_coe`: An element of `ℬ 0` that is a unit
  of `B` is a unit of `ℬ 0`.
* `DCAG.AlgebraicGeometry.RelativeProjGlue.isLocalization_away_map`: Let `ψ : 𝒜 →+*ᵍ ℬ` exhibit `B`
  as the localization of `A` at an element `s` of degree `0`, and let `f : A` be homogeneous. The
  induced map `A⁰_f → B⁰_{ψ f}` exhibits `B⁰_{ψ f}` as the localization of `A⁰_f` at `s / 1`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.RelativeProjGlue

universe u w w'

section GradeZero

variable {B : Type u} {τ : Type w'} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (ℬ : ℕ → τ) [GradedRing ℬ]

/-- An element of `ℬ 0` that is a unit of `B` is a unit of `ℬ 0`. -/
theorem isUnit_of_isUnit_coe {b : ℬ 0} (hb : IsUnit (b : B)) : IsUnit b := by
  have h := hb.map (GradedRing.projZeroRingHom' ℬ)
  rwa [GradedRing.projZeroRingHom'_apply_coe] at h

end GradeZero

section Val

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The fraction underlying the image of a degree-zero element in a homogeneous localization:
`a / 1`, with denominator the unit of the submonoid. -/
theorem val_fromZeroRingHom (x : Submonoid A) (a : 𝒜 0) :
    (fromZeroRingHom 𝒜 x a).val = Localization.mk (a : A) 1 := rfl

end Val

section Brick

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- In `A⁰_f`, multiplication by a power of `s / 1`, for `s` of degree `0`, multiplies the numerator
of a fraction. -/
theorem fromZeroRingHom_pow_mul_mk (s : 𝒜 0) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) (k n : ℕ) {a : A}
    (ha : a ∈ 𝒜 (n • d)) (ha' : (s : A) ^ k * a ∈ 𝒜 (n • d)) :
    fromZeroRingHom 𝒜 (Submonoid.powers f) s ^ k * Away.mk 𝒜 hf n a ha =
      Away.mk 𝒜 hf n ((s : A) ^ k * a) ha' := by
  ext
  simp only [val_mul, val_pow, Away.val_mk, val_fromZeroRingHom, Localization.mk_pow, one_pow,
    Localization.mk_mul, one_mul]

/-- Let `ψ : 𝒜 →+*ᵍ ℬ` exhibit `B` as the localization of `A` at an element `s` of degree `0`, and
let `f : A` be homogeneous. The induced map `A⁰_f → B⁰_{ψ f}` exhibits `B⁰_{ψ f}` as the
localization of `A⁰_f` at `s / 1`. -/
theorem isLocalization_away_map (ψ : 𝒜 →+*ᵍ ℬ) {s : A} (hs : s ∈ 𝒜 0)
    [Algebra A B] (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away s B]
    {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) :
    letI := (Away.map ψ f).toAlgebra
    IsLocalization.Away
      (fromZeroRingHom 𝒜 (Submonoid.powers f) ⟨s, hs⟩) (Away ℬ (ψ f)) := by
  let := (Away.map ψ f).toAlgebra
  have hs' {k n : ℕ} {a : A} (ha : a ∈ 𝒜 n) : s ^ k * a ∈ 𝒜 n := by
    simpa using SetLike.mul_mem_graded (SetLike.pow_mem_graded k hs) ha
  have hmap (a : A) : algebraMap A B a = ψ a := congr($halg a)
  have hmapg : Away.map ψ f (fromZeroRingHom 𝒜 _ ⟨s, hs⟩) =
      fromZeroRingHom ℬ _ (zeroHom 𝒜 ℬ ψ ⟨s, hs⟩) :=
    congr($(awayMap_comp_fromZeroRingHom 𝒜 ℬ ψ f) (⟨s, hs⟩ : 𝒜 0))
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) fun x y hxy ↦ ?_
  · refine (congrArg IsUnit hmapg).mpr ((isUnit_of_isUnit_coe ℬ ?_).map _)
    simpa only [coe_zeroHom_apply] using isUnit_of_isLocalizationAway 𝒜 ℬ ψ s halg
  · obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (ψ.map_mem hf) z
    obtain ⟨a, k, ha, hak⟩ := exists_mem_graded_mul_pow 𝒜 ℬ ψ hs halg hb
    refine ⟨k, Away.mk 𝒜 hf n a ha, ?_⟩
    change _ * Away.map ψ f _ ^ k = Away.map ψ f _
    rw [hmapg, mul_comm, Away.map_mk]
    have hs₀ : ((zeroHom 𝒜 ℬ ψ ⟨s, hs⟩ : ℬ 0) : B) ^ k * b = ψ a := by
      simpa only [mul_comm, coe_zeroHom_apply] using hak.symm
    exact (fromZeroRingHom_pow_mul_mk ℬ _ _ k n hb (hs₀ ▸ ψ.map_mem ha)).trans (by congr)
  · obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf x
    obtain ⟨m, a', ha', rfl⟩ := Away.mk_surjective 𝒜 hf y
    obtain ⟨j, hj⟩ := (Away.mk_eq_mk_iff ℬ (ψ.map_mem hf) n m _ _ (ψ.map_mem ha)
      (ψ.map_mem ha')).1 ((Away.map_mk ..).symm.trans (hxy.trans (Away.map_mk ..)))
    have heq : algebraMap A B (f ^ (j + m) * a) = algebraMap A B (f ^ (j + n) * a') := by
      rwa [hmap, hmap, map_mul, map_mul, map_pow, map_pow]
    obtain ⟨⟨_, i, rfl⟩, hi⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers s) heq
    exact ⟨i, (fromZeroRingHom_pow_mul_mk 𝒜 _ hf i n ha (hs' ha)).trans
      (((Away.mk_eq_mk_iff ..).2 ⟨j, by linear_combination hi⟩).trans
        (fromZeroRingHom_pow_mul_mk 𝒜 _ hf i m ha' (hs' ha')).symm)⟩

end Brick

end DCAG.AlgebraicGeometry.RelativeProjGlue
