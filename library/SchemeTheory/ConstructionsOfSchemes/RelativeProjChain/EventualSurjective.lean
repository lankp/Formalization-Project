/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjChain/EventualSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Graded homomorphisms surjective in all large degrees

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings which is surjective in all
sufficiently large degrees. Its domain of definition `U(ψ)` is `Proj ℬ`, and the induced morphism
`U(ψ) ⟶ Proj 𝒜` is a closed immersion [Stacks, Tag 01N1].

## Main results

* `surjective_awayMap_of_eventually_surjective`: the map `𝒜_{(f)} → ℬ_{(ψ f)}` of degree-zero
  homogeneous localizations is surjective for every homogeneous `f` of positive degree.
* `mapDomain_eq_top_of_eventually_surjective`: [Stacks, Tag 01N0 (1), Tag 01N1 (1)] A homomorphism
  of graded rings which is surjective in all sufficiently large degrees is defined on the whole of
  `Proj ℬ`.
* `isClosedImmersion_mapHom_of_eventually_surjective`: [Stacks, Tag 01N1 (2)] A homomorphism of
  graded rings which is surjective in all sufficiently large degrees induces a closed immersion.

## References

* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public section

open AlgebraicGeometry HomogeneousLocalization TopologicalSpace CategoryTheory Filter
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.RelativeProjChain

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### Lifting homogeneous elements of large degree -/

omit [GradedRing 𝒜] [GradedRing ℬ] in
/-- If `ψ` is surjective in degree `d`, every element of degree `d` of `B` is the image of one of
degree `d` of `A`. -/
theorem exists_mem_map_eq (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Surjective (GradedRingHom.gradedAddHom ψ d))
    {d : ℕ} (hd : N ≤ d) {g : B} (hg : g ∈ ℬ d) :
    ∃ a, a ∈ 𝒜 d ∧ ψ a = g := by
  obtain ⟨⟨a, ha⟩, hae⟩ := hN d hd ⟨g, hg⟩
  refine ⟨a, ha, ?_⟩
  have := congrArg Subtype.val hae
  rwa [GradedRingHom.gradedAddHom_apply_coe] at this

/-- A positive degree repeated at least `N` times is at least `N`. -/
private theorem le_smul_of_pos {N k d : ℕ} (hk : N ≤ k) (hd : 0 < d) : N ≤ k • d :=
  hk.trans (Nat.le_mul_of_pos_right k hd)

/-! ### Surjectivity on degree-zero localizations -/

/-- The map `𝒜_{(f)} → ℬ_{(ψ f)}` of degree-zero homogeneous localizations is surjective for every
homogeneous `f` of positive degree. -/
theorem surjective_awayMap_of_eventually_surjective (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Surjective (GradedRingHom.gradedAddHom ψ d))
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    Function.Surjective (Away.map ψ f) := by
  intro z
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (ψ.map_mem hf) z
  have hlarge : N ≤ (n + N) • d := le_smul_of_pos (Nat.le_add_left N n) hd
  have hbk : b * (ψ f) ^ N ∈ ℬ ((n + N) • d) := by
    rw [add_smul]
    exact SetLike.mul_mem_graded hb (SetLike.pow_mem_graded N (ψ.map_mem hf))
  obtain ⟨a, ha, hae⟩ := exists_mem_map_eq 𝒜 ℬ ψ hN hlarge hbk
  refine ⟨Away.mk 𝒜 hf (n + N) a ha, ?_⟩
  rw [Away.map_mk ψ f hf (n + N) a ha]
  refine HomogeneousLocalization.val_injective _ ?_
  simp only [Away.val_mk, hae]
  rw [Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp only [GradedRingHom.coe_toRingHom]; ring)

/-! ### The domain of definition and the closed immersion -/

omit [GradedRing 𝒜] in
/-- [Stacks, Tag 01N0 (1), Tag 01N1 (1)] A homomorphism of graded rings which is surjective in all
sufficiently large degrees is defined on the whole of `Proj ℬ`. -/
@[stacks 01N1 "part (1): the domain is all of Proj",
  stacks 01N0 "part (1): U(ψ) = Proj B when A_d → B_d is surjective for all d ≫ 0"]
theorem mapDomain_eq_top_of_eventually_surjective (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Surjective (GradedRingHom.gradedAddHom ψ d)) :
    mapDomain 𝒜 ℬ ψ = ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  refine top_le_iff.mp fun y _ ↦ (mem_mapDomain_iff 𝒜 ℬ ψ y).mpr ?_
  obtain ⟨m, g, hm, hg, hgy⟩ := exists_homogeneous_pos_notMem ℬ y
  have hlarge : N ≤ (N + 1) • m := le_smul_of_pos (Nat.le_succ N) hm
  have hpow : g ^ (N + 1) ∈ ℬ ((N + 1) • m) := SetLike.pow_mem_graded _ hg
  obtain ⟨a, ha, hae⟩ := exists_mem_map_eq 𝒜 ℬ ψ hN hlarge hpow
  refine ⟨(N + 1) • m, a, ?_, ha, ?_⟩
  · simpa only [smul_eq_mul] using Nat.mul_pos (Nat.succ_pos N) hm
  · rw [hae]
    exact fun hmem ↦ hgy (y.isPrime.mem_of_pow_mem (N + 1) hmem)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The preimage of `D₊(ψ f)` in the domain of definition, identified with `D₊(ψ f)` and included in
the domain of definition, is the inclusion of the preimage. -/
@[reassoc]
theorem isoOfLE_hom_homOfLE (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) :
    (Scheme.Opens.isoOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hf)).hom ≫
        (AlgebraicGeometry.Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hf) =
      ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)).ι := by
  rw [← cancel_mono (mapDomain 𝒜 ℬ ψ).ι, Category.assoc, Scheme.homOfLE_ι,
    Scheme.Opens.isoOfLE_hom_ι]

/-- Over `D₊(f)` the morphism induced by `ψ` is the morphism of affine schemes attached to `𝒜_{(f)}
→ ℬ_{(ψ f)}`. -/
theorem morphismRestrict_mapHom_eq (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) :
    mapHom 𝒜 ℬ ψ ∣_ Proj.basicOpen 𝒜 f =
      ((mapDomain 𝒜 ℬ ψ).toScheme.isoOfEq
          (mapHom_preimage_basicOpen 𝒜 ℬ ψ f d hf hd)).hom ≫
        (Scheme.Opens.isoOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hf)).hom ≫
        (Proj.basicOpenIsoSpec ℬ (ψ f) (mem_of_mem 𝒜 ℬ ψ hf) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv := by
  rw [← cancel_mono (Proj.basicOpen 𝒜 f).ι, morphismRestrict_ι]
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.basicOpenIsoSpec_hom]
  rw [show Proj.basicOpenToSpec ℬ (ψ f) ≫ Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
      Proj.awayι 𝒜 f hf hd = mapAwayHom 𝒜 ℬ ψ hd hf from rfl,
    ← homOfLE_mapHom 𝒜 ℬ ψ hd hf, isoOfLE_hom_homOfLE_assoc 𝒜 ℬ ψ hd hf,
    Scheme.isoOfEq_hom_ι_assoc]

/-- [Stacks, Tag 01N1 (2)] A homomorphism of graded rings which is surjective in all sufficiently
large degrees induces a closed immersion. -/
@[ega "II 2.9.2" "(i)"]
theorem isClosedImmersion_mapHom_of_eventually_surjective (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Surjective (GradedRingHom.gradedAddHom ψ d)) :
    IsClosedImmersion (mapHom 𝒜 ℬ ψ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨d, f, hd, hf, hfx⟩ := exists_homogeneous_pos_notMem 𝒜 x
  refine ⟨Proj.basicOpen 𝒜 f, (Proj.mem_basicOpen 𝒜 f x).mpr hfx, ?_⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map ψ f))) :=
    IsClosedImmersion.spec_of_surjective _
      (surjective_awayMap_of_eventually_surjective 𝒜 ℬ ψ hN hd hf)
  rw [morphismRestrict_mapHom_eq 𝒜 ℬ ψ hd hf]
  infer_instance

end DCAG.AlgebraicGeometry.RelativeProjChain

end
