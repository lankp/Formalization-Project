/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/PreimageUniformBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.SeparatedCover
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A uniform bound for the cohomology of the inverse images of affine opens

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes with `S` quasi-compact.
There are an integer `N` and a basis of `S` of affine opens `V` such that `H ᵖ(f⁻¹V, ℱ) = 0` for
every quasi-coherent module `ℱ` and every `p ≥ N`.

## Main results

* `AlgebraicGeometry.minimalAffineCoverCardinality_inf_preimage_le`: for `V` and `T` affine opens of
  `S` with `V ⊆ T`, the affine covering number of `A ∩ f⁻¹V` is at most that of `A`, for `A ⊆ f⁻¹T`.
* `AlgebraicGeometry.isBasis_affineOpen_le_cover`: the affine opens contained in some member of an
  open covering form a basis.
* `DCAG.Cohomology.AffineCover.exists_isZero_hgroup_preimage_of_isBasis`: the uniform bound.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 071L](https://stacks.math.columbia.edu/tag/071L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### Affine opens meeting an inverse image -/

/-- Let `V ⊆ T` be affine opens of `S` and let `W` be an affine open of `X` contained in `f⁻¹T`.
Then `W ∩ f⁻¹V` is affine. -/
theorem isAffineOpen_inf_preimage_of_le_preimage (f : X ⟶ S) {W : X.Opens} {T V : S.Opens}
    (hW : IsAffineOpen W) (hT : IsAffineOpen T) (hV : IsAffineOpen V)
    (hWT : W ≤ f ⁻¹ᵁ T) (hVT : V ≤ T) : IsAffineOpen (W ⊓ f ⁻¹ᵁ V) := by
  have : IsAffine W.toScheme := hW
  have : IsAffine T.toScheme := hT
  have himage : T.ι ''ᵁ (T.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVT
  have hpre : IsAffineOpen (f.resLE T W hWT ⁻¹ᵁ (T.ι ⁻¹ᵁ V)) :=
    (hV.preimage_of_isOpenImmersion T.ι (hVT.trans (Scheme.Opens.opensRange_ι T).ge)).preimage _
  rw [Scheme.Hom.resLE_preimage, himage] at hpre
  have himg := hpre.image_of_isOpenImmersion W.ι
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at himg

/-- An affine open cover of `A ⊆ f⁻¹T` by `n` opens gives one of `A ⊓ f⁻¹V` by `n` opens. -/
private theorem minimalAffineCoverCardinality_inf_preimage_le_of_iSup_eq (f : X ⟶ S)
    {A : X.Opens} {T V : S.Opens} (hT : IsAffineOpen T) (hV : IsAffineOpen V)
    (hAT : A ≤ f ⁻¹ᵁ T) (hVT : V ≤ T) {n : ℕ} (W : Fin n → X.Opens)
    (hW : ∀ i, IsAffineOpen (W i)) (hWcover : iSup W = A) :
    minimalAffineCoverCardinality (A ⊓ f ⁻¹ᵁ V) ≤ n := by
  refine Nat.sInf_le ⟨fun i ↦ W i ⊓ f ⁻¹ᵁ V, fun i ↦
    isAffineOpen_inf_preimage_of_le_preimage f (hW i) hT hV
      (((le_iSup W i).trans hWcover.le).trans hAT) hVT, ?_⟩
  rw [← iSup_inf_eq, hWcover]

/-- Let `V ⊆ T` be affine opens of `S` and let `A` be a quasi-compact open of `X` contained in
`f⁻¹T`. The affine covering number of `A ∩ f⁻¹V` is at most that of `A`. -/
theorem minimalAffineCoverCardinality_inf_preimage_le (f : X ⟶ S) {A : X.Opens} {T V : S.Opens}
    (hA : IsCompact (A : Set X)) (hT : IsAffineOpen T) (hV : IsAffineOpen V)
    (hAT : A ≤ f ⁻¹ᵁ T) (hVT : V ≤ T) :
    minimalAffineCoverCardinality (A ⊓ f ⁻¹ᵁ V) ≤ minimalAffineCoverCardinality A := by
  classical
  obtain ⟨W, hW, hWcover⟩ := exists_affine_cover_card_eq A hA
  exact minimalAffineCoverCardinality_inf_preimage_le_of_iSup_eq f hT hV hAT hVT W hW hWcover

/-- Let `V ⊆ T` be affine opens of `S` with `f⁻¹T` quasi-separated and covered by `n` affine opens
`U i`.  For every set `J` of indices, `#J + t(f⁻¹V ∩ ⋂_{i ∈ J} U i) - 1 ≤ n + max_I t(⋂_{i ∈ I} U
i)`, where `t` is the affine covering number. -/
private theorem card_add_minimalAffineCoverCardinality_inf_preimage_le (f : X ⟶ S) {T V : S.Opens}
    (hT : IsAffineOpen T) (hV : IsAffineOpen V) (hVT : V ≤ T)
    (hTqs : IsQuasiSeparated ((f ⁻¹ᵁ T : X.Opens) : Set X))
    {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hUcover : iSup U = f ⁻¹ᵁ T)
    (J : Finset (Fin n)) :
    J.card + minimalAffineCoverCardinality ((f ⁻¹ᵁ V : X.Opens) ⊓ J.inf U) - 1 ≤
      n + Finset.univ.sup fun I : Finset (Fin n) ↦ minimalAffineCoverCardinality (I.inf U) := by
  have hUle : ∀ i, U i ≤ f ⁻¹ᵁ T := fun i ↦ (le_iSup U i).trans hUcover.le
  have hJcard : J.card ≤ n := by simpa using Finset.card_le_univ J
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · have hsmall : minimalAffineCoverCardinality
        ((f ⁻¹ᵁ V : X.Opens) ⊓ (∅ : Finset (Fin n)).inf U) ≤ n := by
      have h := minimalAffineCoverCardinality_inf_preimage_le_of_iSup_eq f hT hV le_rfl hVT
        U hU hUcover
      simpa [inf_eq_right.mpr (Scheme.Hom.preimage_mono f hVT)] using h
    simp only [Finset.card_empty]
    lia
  · obtain ⟨i₀, hi₀⟩ := id hJne
    have hJle : J.inf U ≤ f ⁻¹ᵁ T := (Finset.inf_le hi₀).trans (hUle i₀)
    have h1 : minimalAffineCoverCardinality ((f ⁻¹ᵁ V : X.Opens) ⊓ J.inf U) ≤
        minimalAffineCoverCardinality (J.inf U) := by
      have h := minimalAffineCoverCardinality_inf_preimage_le f
        (isCompact_finset_inf hTqs U hUle (fun i ↦ (hU i).isCompact) hJne) hT hV hJle hVT
      rwa [inf_comm] at h
    have h2 : minimalAffineCoverCardinality (J.inf U) ≤ Finset.univ.sup
        (fun I : Finset (Fin n) ↦ minimalAffineCoverCardinality (I.inf U)) :=
      Finset.le_sup (f := fun I : Finset (Fin n) ↦ minimalAffineCoverCardinality (I.inf U))
        (Finset.mem_univ J)
    lia

/-! ### The affine opens below a covering form a basis -/

/-- If the opens `W i` cover the scheme `S`, the affine opens of `S` contained in some `W i` form a
basis of the topology. -/
@[ega "I 2.1.3" "more general"]
theorem isBasis_affineOpen_le_cover {ι : Type*} (W : ι → S.Opens) (hW : ⨆ i, W i = ⊤) :
    Opens.IsBasis {V : S.Opens | IsAffineOpen V ∧ ∃ i, V ≤ W i} := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  have hxtop : x ∈ ⨆ i, W i := by
    rw [hW]
    exact trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxtop
  obtain ⟨V, hVmem, hxV, hVle⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show x ∈ U ⊓ W i from ⟨hx, hi⟩)
  exact ⟨V, ⟨hVmem, i, hVle.trans inf_le_right⟩, hxV, hVle.trans inf_le_left⟩

end AlgebraicGeometry

namespace DCAG.Cohomology.AffineCover

variable {X S : Scheme.{u}}

/-- Let `T` be an affine open of `S` whose preimage is quasi-separated and covered by the affine
opens `U₁, …, Uₙ`.  For every affine open `V ⊆ T` and every quasi-coherent module `ℱ`, the groups
`H ᵖ(f⁻¹V, ℱ)` are zero for `p ≥ n + N`, where `N` bounds the numbers of affine opens which cover an
intersection of some of the `Uᵢ`. -/
private theorem isZero_hgroup_preimage_of_le (f : X ⟶ S) [QuasiCompact f] {T V : S.Opens}
    (hT : IsAffineOpen T) (hV : IsAffineOpen V) (hVT : V ≤ T)
    (hTqs : IsQuasiSeparated ((f ⁻¹ᵁ T : X.Opens) : Set X)) {n : ℕ} (U : Fin n → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hUcover : iSup U = f ⁻¹ᵁ T) (F : X.Modules)
    [F.IsQuasicoherent] {p : ℕ} (hp : n + Finset.univ.sup
      (fun I : Finset (Fin n) ↦ minimalAffineCoverCardinality (I.inf U)) ≤ p) :
    IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) p F) := by
  classical
  have hUle (i : Fin n) : U i ≤ f ⁻¹ᵁ T := (le_iSup U i).trans hUcover.le
  have hUsep (i : Fin n) : Scheme.IsSeparated ((U i : X.Opens) : Scheme) := by
    have : IsAffine (U i).toScheme := hU i
    infer_instance
  have hVle : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ T := Scheme.Hom.preimage_mono f hVT
  have hinter (i : Fin n) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ V) (hWc : IsCompact (W : Set X)) :
      IsCompact ((W ⊓ U i : X.Opens) : Set X) :=
    hTqs W (U i) (hW.trans hVle) W.2 hWc (hUle i) (U i).2 (hU i).isCompact
  have hcover : f ⁻¹ᵁ V ⊓ (Finset.univ : Finset (Fin n)).sup U = f ⁻¹ᵁ V := by
    rw [Finset.sup_univ_eq_iSup, hUcover, inf_eq_left.mpr hVle]
  have hvan := isZero_hgroup_of_finset_cover_of_inter_isCompact (f ⁻¹ᵁ V)
    (f.isCompact_preimage hV.isCompact) U hUsep hinter F Finset.univ _
    (fun J _ ↦ card_add_minimalAffineCoverCardinality_inf_preimage_le f hT hV hVT
      hTqs U hU hUcover J) p hp
  rwa [hcover] at hvan

/-- Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes with `S`
quasi-compact.  There are an integer `N` and a basis `B` of the topology of `S` consisting of affine
opens such that `H ᵖ(f⁻¹V, ℱ) = 0` for every `V ∈ B`, every quasi-coherent module `ℱ` and every `p ≥
N`. -/
theorem exists_isZero_hgroup_preimage_of_isBasis (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ (N : ℕ) (B : Set S.Opens), Opens.IsBasis B ∧ (∀ V ∈ B, IsAffineOpen V) ∧
      ∀ V ∈ B, ∀ F : X.Modules, F.IsQuasicoherent → ∀ p : ℕ, N ≤ p →
        IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) p F) := by
  obtain ⟨m, T, hT, hTcover⟩ := exists_fin_affine_cover_of_isCompact (⊤ : S.Opens)
    (by simpa using isCompact_univ (X := S))
  have hcov (j : Fin m) : ∃ n, ∃ U : Fin n → X.Opens,
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = f ⁻¹ᵁ T j :=
    exists_fin_affine_cover_of_isCompact _ (f.isCompact_preimage (hT j).isCompact)
  choose t U hU hUcover using hcov
  let b (j : Fin m) := t j + Finset.univ.sup
    fun I : Finset (Fin (t j)) ↦ minimalAffineCoverCardinality (I.inf (U j))
  refine ⟨Finset.univ.sup b, {V : S.Opens | IsAffineOpen V ∧ ∃ j, V ≤ T j},
    isBasis_affineOpen_le_cover T hTcover, fun _ hV ↦ hV.1, ?_⟩
  rintro V ⟨hV, j, hVT⟩ F _ p hp
  exact isZero_hgroup_preimage_of_le f (hT j) hV hVT
    (f.isQuasiSeparated_preimage (hT j).isQuasiSeparated) (U j) (hU j) (hUcover j) F
    ((Finset.le_sup (f := b) (Finset.mem_univ j)).trans hp)

end DCAG.Cohomology.AffineCover

end
