/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjChain/EventualBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective

/-!
# Graded homomorphisms bijective in all large degrees

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings which is bijective in all
sufficiently large degrees. Then `U(ψ) = Proj ℬ`, the induced morphism `Proj ℬ ⟶ Proj 𝒜` is an
isomorphism, and so are the comparison maps of the twists [Stacks, Tag 07ZE].

## Main results

* `injective_awayMap_of_eventually_bijective`: if `ψ` is bijective in all large degrees and `f` is
  homogeneous of positive degree, the map `𝒜_{(f)} → ℬ_{(ψ f)}` is injective.
* `isIso_ofHom_awayMap_of_eventually_bijective`: if `ψ` is bijective in all large degrees and `f` is
  homogeneous of positive degree, the map `𝒜_{(f)} → ℬ_{(ψ f)}` is an isomorphism.
* `mapDomain_eq_top_of_eventually_bijective`: [Stacks, Tag 07ZE (1)] A homomorphism of graded rings
  which is bijective in all large degrees is defined on all of `Proj ℬ`.
* `isIso_mapHom_of_eventually_bijective`: [Stacks, Tag 07ZE (2)] A homomorphism of graded rings
  which is bijective in all large degrees induces an isomorphism `U(ψ) ⟶ Proj 𝒜`.

## References

* [Stacks Project, Tag 07ZE](https://stacks.math.columbia.edu/tag/07ZE)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousLocalization TopologicalSpace CategoryTheory Filter Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.RelativeProjChain

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The maps of degree-zero homogeneous localizations -/

/-- If `ψ` is bijective in all large degrees and `f` is homogeneous of positive degree, the map
`𝒜_{(f)} → ℬ_{(ψ f)}` is injective. -/
theorem injective_awayMap_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Bijective (GradedRingHom.gradedAddHom ψ d))
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    Function.Injective (Away.map ψ f) := by
  intro x y hxy
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf x
  obtain ⟨l, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hf y
  apply HomogeneousLocalization.val_injective
  have hval := congrArg HomogeneousLocalization.val hxy
  simp only [Away.map_mk, Away.val_mk] at hval
  rw [Localization.mk_eq_mk'] at hval
  obtain ⟨⟨_, j, rfl⟩, hc⟩ := (IsLocalization.eq (S := Localization.Away (ψ f))).mp hval
  have hm : N ≤ (j + N + l + k) * d := by nlinarith [Nat.one_le_of_lt hd]
  have hmem : ∀ p q : ℕ, ∀ c : A, c ∈ 𝒜 (p * d) →
      f ^ (j + N) * (f ^ q * c) ∈ 𝒜 ((j + N + q + p) * d) := fun p q c hc ↦ by
    simpa [nsmul_eq_mul, Nat.add_mul, add_assoc, add_comm, add_left_comm, mul_assoc] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded (j + N) hf)
        (SetLike.mul_mem_graded (SetLike.pow_mem_graded q hf) hc)
  have hu := hmem k l a ha
  have hv := hmem l k b hb
  have himg : ψ (f ^ (j + N) * (f ^ l * a)) = ψ (f ^ (j + N) * (f ^ k * b)) := by
    simpa [map_mul, pow_add, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z : B ↦ (ψ f) ^ N * z) hc
  have hsub : (⟨f ^ (j + N) * (f ^ l * a), hu⟩ : 𝒜 ((j + N + l + k) * d)) =
      ⟨f ^ (j + N) * (f ^ k * b), by rwa [add_right_comm]⟩ :=
    (hN _ hm).injective (Subtype.ext himg)
  let pk : Submonoid.powers f := ⟨f ^ k, ⟨k, rfl⟩⟩
  let pl : Submonoid.powers f := ⟨f ^ l, ⟨l, rfl⟩⟩
  have hloc : Localization.mk a pk = Localization.mk b pl := by
    rw [Localization.mk_eq_mk']
    refine (IsLocalization.eq (S := Localization.Away f)).2 ⟨⟨f ^ (j + N), j + N, rfl⟩, ?_⟩
    simpa [pk, pl, mul_assoc, mul_left_comm, mul_comm] using congrArg Subtype.val hsub
  simpa [Away.val_mk, pk, pl] using hloc

/-- If `ψ` is bijective in all large degrees and `f` is homogeneous of positive degree, the map
`𝒜_{(f)} → ℬ_{(ψ f)}` is an isomorphism. -/
theorem isIso_ofHom_awayMap_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Bijective (GradedRingHom.gradedAddHom ψ d))
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    IsIso (CommRingCat.ofHom (Away.map ψ f)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨injective_awayMap_of_eventually_bijective 𝒜 ℬ ψ hN hd hf,
    surjective_awayMap_of_eventually_surjective 𝒜 ℬ ψ
      (fun e he ↦ (hN e he).surjective) hd hf⟩

/-! ### Assertion (1): the domain of definition is everything -/

omit [GradedRing 𝒜] in
/-- [Stacks, Tag 07ZE (1)] A homomorphism of graded rings which is bijective in all large degrees is
defined on all of `Proj ℬ`. -/
@[stacks 07ZE "part (1), the domain is all of Proj B"]
theorem mapDomain_eq_top_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Bijective (GradedRingHom.gradedAddHom ψ d)) :
    mapDomain 𝒜 ℬ ψ = ⊤ :=
  mapDomain_eq_top_of_eventually_surjective 𝒜 ℬ ψ (hψ.mono fun _ h ↦ h.surjective)

/-! ### Assertion (2): the induced morphism of schemes is an isomorphism -/

/-- [Stacks, Tag 07ZE (2)] A homomorphism of graded rings which is bijective in all large degrees
induces an isomorphism `U(ψ) ⟶ Proj 𝒜`. -/
theorem isIso_mapHom_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Bijective (GradedRingHom.gradedAddHom ψ d)) :
    IsIso (mapHom 𝒜 ℬ ψ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x ↦ ?_
  obtain ⟨d, f, hd, hf, hfx⟩ := exists_homogeneous_pos_notMem 𝒜 x
  refine ⟨Proj.basicOpen 𝒜 f, (Proj.mem_basicOpen 𝒜 f x).mpr hfx, ?_⟩
  have : IsIso (CommRingCat.ofHom (Away.map ψ f)) :=
    isIso_ofHom_awayMap_of_eventually_bijective 𝒜 ℬ ψ hN hd hf
  rw [MorphismProperty.isomorphisms.iff, morphismRestrict_mapHom_eq 𝒜 ℬ ψ hd hf]
  infer_instance

end DCAG.AlgebraicGeometry.RelativeProjChain

end
