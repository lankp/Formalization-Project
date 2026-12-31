/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjClosedImmersion/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal

/-!
# `Proj` of a graded quotient is a closed subscheme

Let `f : 𝒜 →+*ᵍ ℬ` be a graded ring map with `ℬ₊ ≤ 𝒜₊.map f`.  If `𝒜 d ⟶ ℬ d` is surjective
for large `d`, then `Proj ℬ ⟶ Proj 𝒜` is a closed immersion.

## Main definitions

* `DCAG.Proj.SurjectiveInLargeDegrees`: the maps `𝒜 d ⟶ ℬ d` are surjective for large `d`.

## Main results

* `AlgebraicGeometry.Proj.surjective_awayMap`: then the maps `𝒜_{(s)} ⟶ ℬ_{(f s)}` are surjective.
* `AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjectiveInLargeDegrees`: and `Proj ℬ ⟶ Proj 𝒜`
  is a closed immersion.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public section

open CategoryTheory Limits HomogeneousIdeal HomogeneousLocalization Graded

namespace GradedRingHom

variable {ι A B σ τ : Type*} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
  [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A surjective map of graded rings is surjective in every degree. -/
private theorem exists_mem_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) {i : ι} {b : B}
    (hb : b ∈ ℬ i) : ∃ a ∈ 𝒜 i, f a = b := by
  obtain ⟨x, rfl⟩ := hf b
  refine ⟨DirectSum.decompose 𝒜 x i, Subtype.prop _, ?_⟩
  rw [f.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]

end GradedRingHom

namespace DCAG.Proj

variable {A B σ τ : Type*} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The hypothesis of [Stacks, Tag 01N0], part (2): the map `𝒜 d ⟶ ℬ d` is surjective for every
sufficiently large `d`. -/
@[ega "II 3.6.1" "special case"]
def SurjectiveInLargeDegrees (f : 𝒜 →+*ᵍ ℬ) : Prop :=
  ∃ D : ℕ, ∀ d, D ≤ d → ∀ b ∈ ℬ d, ∃ a ∈ 𝒜 d, f a = b

/-- A surjective map of graded rings is surjective in large degrees. -/
theorem SurjectiveInLargeDegrees.of_surjective {f : 𝒜 →+*ᵍ ℬ} (hf : Function.Surjective f) :
    SurjectiveInLargeDegrees f :=
  ⟨0, fun _ _ _ hb ↦ f.exists_mem_of_surjective hf hb⟩

end DCAG.Proj

namespace AlgebraicGeometry.Proj

open DCAG.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ}

/-- The fractions `b tᵐ / tⁿ⁺ᵐ` and `b / tⁿ` are equal. -/
private theorem awayMk_mul_pow {d : ℕ} {t : B} (ht : t ∈ ℬ d) (n m : ℕ) {b : B}
    (hb : b ∈ ℬ (n • d)) (hb' : b * t ^ m ∈ ℬ ((n + m) • d)) :
    Away.mk ℬ ht (n + m) (b * t ^ m) hb' = Away.mk ℬ ht n b hb := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff]
  exact Localization.r_iff_exists.mpr ⟨1, by simp [pow_add]; ring⟩

/-- If `f` is surjective in large degrees and `s` has positive degree, the map `𝒜_{(s)} ⟶ ℬ_{(f s)}`
is surjective. -/
theorem surjective_awayMap (f : 𝒜 →+*ᵍ ℬ) (hf : SurjectiveInLargeDegrees f) {i : ℕ} (hi : 0 < i)
    (s : A) (hs : s ∈ 𝒜 i) : Function.Surjective (Away.map f s) := by
  obtain ⟨D, hD⟩ := hf
  intro y
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (map_mem f hs) y
  have hb' : b * f s ^ D ∈ ℬ ((n + D) • i) := by
    rw [add_smul]
    exact SetLike.mul_mem_graded hb (SetLike.pow_mem_graded D (map_mem f hs))
  obtain ⟨a, ha, hfa⟩ := hD ((n + D) • i)
    (by simpa using (Nat.le_add_left D n).trans (Nat.le_mul_of_pos_right (n + D) hi))
    (b * f s ^ D) hb'
  refine ⟨Away.mk 𝒜 hs (n + D) a ha, ?_⟩
  rw [Away.map_mk, ← awayMk_mul_pow (map_mem f hs) n D hb hb',
    HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk, hfa]

/-- The morphism `Proj ℬ ⟶ Proj 𝒜` is a closed immersion if `Spec ℬ_{(f s)} ⟶ Spec 𝒜_{(s)}` is one
for every homogeneous `s` of positive degree. -/
theorem isClosedImmersion_map (hf : ℬ₊ ≤ 𝒜₊.map f)
    (H : ∀ {i : ℕ} (_hi : 0 < i) (s : A) (_hs : s ∈ 𝒜 i),
      IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map f s)))) :
    IsClosedImmersion (Proj.map f hf) := by
  refine IsZariskiLocalAtTarget.of_openCover (affineOpenCover 𝒜).openCover ?_
  rintro ⟨i, a⟩
  have hsq := (isPullback_awayι_map f hf i.2 (a : A) a.2).flip
  change IsClosedImmersion (pullback.snd (Proj.map f hf) (awayι 𝒜 (a : A) a.2 i.2))
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    hsq.isoPullback.hom _).mp ?_
  have h := H i.2 (a : A) a.2
  rw [← hsq.isoPullback_hom_snd] at h
  exact h

/-- If `𝒜 d ⟶ ℬ d` is surjective for large `d`, then `Proj ℬ ⟶ Proj 𝒜` is a closed immersion
([Stacks, Tag 01N0], part (2)). -/
theorem isClosedImmersion_map_of_surjectiveInLargeDegrees (hf : ℬ₊ ≤ 𝒜₊.map f)
    (hfd : SurjectiveInLargeDegrees f) : IsClosedImmersion (Proj.map f hf) :=
  isClosedImmersion_map hf fun hi s hs ↦
    IsClosedImmersion.spec_of_surjective _ (surjective_awayMap f hfd hi s hs)

/-- If `f : 𝒜 →+*ᵍ ℬ` is surjective, then `Proj ℬ ⟶ Proj 𝒜` is a closed immersion. -/
@[ega "II 2.9.2" "(i), special case", ega "II 3.6.2" "(i), special case"]
theorem isClosedImmersion_map_of_surjective (hf : ℬ₊ ≤ 𝒜₊.map f) (hfs : Function.Surjective f) :
    IsClosedImmersion (Proj.map f hf) :=
  isClosedImmersion_map_of_surjectiveInLargeDegrees hf (.of_surjective hfs)

end AlgebraicGeometry.Proj
