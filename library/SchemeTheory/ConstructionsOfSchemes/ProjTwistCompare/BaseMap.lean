/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompare/BaseMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY

/-!
# The points and the fibres of the morphism induced by a graded ring homomorphism

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings and `U(ψ) ⟶ Proj 𝒜` the induced
morphism. It sends the homogeneous prime of `y ∈ U(ψ)` to its preimage under `ψ`. For `x` the image
of `y`, the map `a / s ↦ ψ a / ψ s` of localizations sends the fibre of `𝒪_{Proj 𝒜}(n)` at `x` to
the fibre of `𝒪_{Proj ℬ}(n)` at `y`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistCompare.notMem_mapHom_base_iff`: Let `f` be homogeneous of any
  degree. A point of `U(ψ)` omits `ψ f` if and only if its image omits `f`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.mapHom_base_asHomogeneousIdeal`: The homogeneous prime of
  the image of `y ∈ U(ψ)` is the inverse image under `ψ` of that of `y`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.notMem_of_notMem`: If a homogeneous element lies in no
  prime of the image of an open `V ⊆ U(ψ)`, then its image under `ψ` lies in no prime of `V`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.homogeneousFibreMap` and
  `DCAG.AlgebraicGeometry.ProjTwistCompare.fibreMap`: the map `a / s ↦ ψ a / ψ s` on the fibres of
  the structure sheaves and of the twists.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.map_mem_integerGrading` and
  `DCAG.AlgebraicGeometry.ProjTwistCompare.map_mem_twistGrading`: a graded homomorphism preserves
  the integer-extended grading and its shifts.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.ProjTwistCompare

attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The identification of points -/

/-- Let `f` be homogeneous of positive degree. A point of `U(ψ)` omits `ψ f` if and only if its
image omits `f`. -/
theorem notMem_mapHom_base_iff_of_pos (ψ : 𝒜 →+*ᵍ ℬ)
    (y : (mapDomain 𝒜 ℬ ψ).toScheme) {k : ℕ} (hk : 0 < k) {f : A} (hf : f ∈ 𝒜 k) :
    f ∉ ((mapHom 𝒜 ℬ ψ).base y).asHomogeneousIdeal ↔
      ψ f ∉ (y.1 : ProjectiveSpectrum ℬ).asHomogeneousIdeal := by
  have h := mapHom_preimage_basicOpen 𝒜 ℬ ψ f k hf hk
  have h1 : ((mapHom 𝒜 ℬ ψ).base y ∈ Proj.basicOpen 𝒜 f) ↔
      (y.1 ∈ Proj.basicOpen ℬ (ψ f)) := by
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hm' : y ∈ mapHom 𝒜 ℬ ψ ⁻¹ᵁ Proj.basicOpen 𝒜 f := hm
      rw [h] at hm'
      exact hm'
    · have hm' : y ∈ (mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f) := hm
      rw [← h] at hm'
      exact hm'
  simpa only [Proj.mem_basicOpen] using h1

/-- Let `f` be homogeneous of any degree. A point of `U(ψ)` omits `ψ f` if and only if its image
omits `f`. -/
theorem notMem_mapHom_base_iff (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme)
    {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    f ∉ ((mapHom 𝒜 ℬ ψ).base y).asHomogeneousIdeal ↔
      ψ f ∉ (y.1 : ProjectiveSpectrum ℬ).asHomogeneousIdeal := by
  obtain ⟨e, g, he, hg, hgy⟩ := (mem_mapDomain_iff 𝒜 ℬ ψ y.1).mp y.2
  have hgx : g ∉ ((mapHom 𝒜 ℬ ψ).base y).asHomogeneousIdeal :=
    (notMem_mapHom_base_iff_of_pos 𝒜 ℬ ψ y he hg).mpr hgy
  have h2 := notMem_mapHom_base_iff_of_pos 𝒜 ℬ ψ y (k := k + e) (by lia)
    (SetLike.mul_mem_graded hf hg)
  rw [map_mul] at h2
  refine ⟨fun hfx hfy ↦ ?_, fun hfy hfx ↦ ?_⟩
  · refine hgx ?_
    rcases ((mapHom 𝒜 ℬ ψ).base y).isPrime.mem_or_mem
      (show f * g ∈ _ from by
        by_contra hh
        exact (h2.mp hh) (Ideal.mul_mem_right _ _ hfy)) with h | h
    · exact absurd h hfx
    · exact h
  · refine hgy ?_
    rcases (y.1 : ProjectiveSpectrum ℬ).isPrime.mem_or_mem
      (show ψ f * ψ g ∈ _ from by
        by_contra hh
        exact (h2.mpr hh) (Ideal.mul_mem_right _ _ hfx)) with h | h
    · exact absurd h hfy
    · exact h

/-- The homogeneous prime of the image of `y ∈ U(ψ)` is the inverse image under `ψ` of that of `y`.
-/
@[ega "II 2.8.1"]
theorem mapHom_base_asHomogeneousIdeal (ψ : 𝒜 →+*ᵍ ℬ)
    (y : (mapDomain 𝒜 ℬ ψ).toScheme) :
    ((mapHom 𝒜 ℬ ψ).base y).asHomogeneousIdeal =
      (y.1 : ProjectiveSpectrum ℬ).asHomogeneousIdeal.comap ψ :=
  HomogeneousIdeal.ext' fun _ a ha ↦ by
    have h := notMem_mapHom_base_iff 𝒜 ℬ ψ y ha
    exact ⟨fun hm ↦ by by_contra hh; exact (h.mpr hh) hm,
      fun hm ↦ by by_contra hh; exact (h.mp hh) hm⟩

/-- If a homogeneous element lies in no prime of the image of an open `V ⊆ U(ψ)`, then its image
under `ψ` lies in no prime of `V`. -/
theorem notMem_of_notMem (ψ : 𝒜 →+*ᵍ ℬ) {k : ℕ} {s : A} (hs : s ∈ 𝒜 k)
    (y : (mapDomain 𝒜 ℬ ψ).toScheme)
    (h : s ∉ ((mapHom 𝒜 ℬ ψ).base y).asHomogeneousIdeal) :
    ψ s ∉ (y.1 : ProjectiveSpectrum ℬ).asHomogeneousIdeal :=
  (notMem_mapHom_base_iff 𝒜 ℬ ψ y hs).mp h

/-! ### Degree preservation on the twisting gradings -/

omit [GradedRing 𝒜] [GradedRing ℬ] in
/-- A graded ring homomorphism preserves the grading extended to `ℤ` by zero. -/
theorem map_mem_integerGrading (ψ : 𝒜 →+*ᵍ ℬ) (i : ℤ) {m : A}
    (hm : m ∈ integerGrading (S := A) 𝒜 i) : ψ m ∈ integerGrading (S := B) ℬ i := by
  by_cases hi : 0 ≤ i
  · have hA : integerGrading (S := A) 𝒜 i = homogeneousSubmodule (S := A) 𝒜 i.toNat := by
      simp [integerGrading, hi]
    have hB : integerGrading (S := B) ℬ i = homogeneousSubmodule (S := B) ℬ i.toNat := by
      simp [integerGrading, hi]
    rw [hA, mem_homogeneousSubmodule] at hm
    rw [hB, mem_homogeneousSubmodule]
    exact ψ.map_mem hm
  · have hA : integerGrading (S := A) 𝒜 i = ⊥ := by simp [integerGrading, hi]
    have hB : integerGrading (S := B) ℬ i = ⊥ := by simp [integerGrading, hi]
    rw [hA, Submodule.mem_bot] at hm
    rw [hB, Submodule.mem_bot, hm, map_zero]

omit [GradedRing 𝒜] [GradedRing ℬ] in
/-- A graded ring homomorphism preserves every shift of the grading: a homogeneous numerator
for `𝒪_{Proj 𝒜}(n)` goes to one for `𝒪_{Proj ℬ}(n)`. -/
theorem map_mem_twistGrading (ψ : 𝒜 →+*ᵍ ℬ) (n i : ℤ) {m : A}
    (hm : m ∈ twistGrading (S := A) 𝒜 n i) : ψ m ∈ twistGrading (S := B) ℬ n i :=
  map_mem_integerGrading 𝒜 ℬ ψ (i + n) hm

/-! ### The comparison map on fibres -/

section fibre

variable (ψ : 𝒜 →+*ᵍ ℬ) (x : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ)
  (h : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap ψ)

/-- The map `a / s ↦ ψ a / ψ s` on the fibres of the structure sheaves at two homogeneous primes
related by `ψ`. -/
def homogeneousFibreMap :
    AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal →+* AtPrime ℬ y.asHomogeneousIdeal.toIdeal :=
  HomogeneousLocalization.localRingHom ψ _ _ (congrArg HomogeneousIdeal.toIdeal h)

/-- The map `a / s ↦ ψ a / ψ s` on the fibres of the twisting sheaves, which are localizations of
`A` and of `B`. -/
def fibreMap :
    ModuleFiber (M := A) 𝒜 x →+* ModuleFiber (M := B) ℬ y :=
  Localization.localRingHom _ _ (ψ : A →+* B) (congrArg HomogeneousIdeal.toIdeal h)

/-- The comparison map on fibres sends `a / s` to `ψ a / ψ s`. -/
theorem fibreMap_mk (a s : A) (hs : s ∉ x.asHomogeneousIdeal.toIdeal)
    (hψs : ψ s ∉ y.asHomogeneousIdeal.toIdeal) :
    fibreMap 𝒜 ℬ ψ x y h (LocalizedModule.mk a ⟨s, hs⟩) =
      LocalizedModule.mk (ψ a) ⟨ψ s, hψs⟩ :=
  Localization.localRingHom_mk _ _ _ _ a ⟨s, hs⟩

/-- On the fibres of the structure sheaves, `homogeneousFibreMap` is the restriction of `fibreMap`.
-/
theorem val_homogeneousFibreMap (z : AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :
    (homogeneousFibreMap 𝒜 ℬ ψ x y h z).val = fibreMap 𝒜 ℬ ψ x y h z.val :=
  HomogeneousLocalization.val_localRingHom z

end fibre

end DCAG.AlgebraicGeometry.ProjTwistCompare
