/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/OpenSubsetFpqc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fpqc.StandardRefinement

/-!
# Descent of opens along an fpqc covering

Let $\{f_i : X_i \to T\}$ be an fpqc covering. Opens $W_i \subseteq X_i$ whose preimages in
$X_i \times_T X_j$ agree are the preimages of a unique open of $T$.

## Main results

* `AlgebraicGeometry.isQuotientMap_sigma_of_mem_fpqcPrecoverage`: the map from the topological sum
  of the $X_i$ to $T$ is a quotient map.
* `AlgebraicGeometry.existsUnique_isOpen_preimage_eq_of_mem_fpqcPrecoverage`: descent of opens.
* `AlgebraicGeometry.fpqc_jointly_surjective`: the members of an fpqc covering are jointly
  surjective.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 02JY](https://stacks.math.columbia.edu/tag/02JY)
* [Stacks Project, Tag 03N0](https://stacks.math.columbia.edu/tag/03N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- The map from the disjoint union of the sources of a family of morphisms of schemes to their
common target. -/
private def sigmaPointMap {I : Type v} {T : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ T) : (Σ i, (X i : Type u)) → T :=
  fun p ↦ (f p.1) p.2

private lemma continuous_sigmaPointMap {I : Type v} {T : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ T) : Continuous (sigmaPointMap f) :=
  continuous_sigma fun i ↦ (f i).continuous

/-- The case of `isQuotientMap_sigma_of_mem_fpqcPrecoverage` where the target is affine. -/
private theorem isQuotientMap_sigmaPointMap_of_isAffine {I : Type v} {T : Scheme.{u}}
    [IsAffine T] (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ T)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T) :
    Topology.IsQuotientMap (sigmaPointMap f) := by
  classical
  let 𝒰 : PreZeroHypercover.{v} T := { I₀ := I, X := X, f := f }
  obtain ⟨n, 𝒱, φ, hn, -, -⟩ := exists_fin_affineCover_flat_hom_of_mem_fpqcPrecoverage 𝒰 hf
  -- Move the finite index type of the refining family into the universe of the schemes.
  let e : ULift.{u} (Fin n) ≃ 𝒱.I₀ := Equiv.ulift.trans (Equiv.cast hn.symm)
  let R : ULift.{u} (Fin n) → CommRingCat.{u} := fun k ↦ 𝒱.X (e k)
  let h : ∀ k, Spec (R k) ⟶ T := fun k ↦ 𝒱.f (e k)
  have hhflat (k : ULift.{u} (Fin n)) : Flat (h k) := 𝒱.map_prop (e k)
  have haff : IsAffine (∐ fun k ↦ Spec (R k)) := .of_isIso (sigmaSpec R)
  set g : (∐ fun k ↦ Spec (R k)) ⟶ T := Sigma.desc h with hg
  have hgsurj : Surjective g := by
    refine Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun t ↦ ?_)
    refine Set.mem_iUnion.mpr ⟨e.symm (𝒱.idx t), ?_⟩
    change t ∈ Set.range (𝒱.f (e (e.symm (𝒱.idx t))))
    rw [e.apply_symm_apply]
    exact 𝒱.covers t
  have hgq : Topology.IsQuotientMap g.base := Flat.isQuotientMap_of_surjective g
  set p : (Σ k, (Spec (R k) : Type u)) → (Σ i, (X i : Type u)) :=
    fun q ↦ ⟨φ.s₀ (e q.1), (φ.h₀ (e q.1)) q.2⟩ with hp
  have hcont : Continuous p := continuous_sigma fun k ↦
    (continuous_sigmaMk (σ := fun i ↦ (X i : Type u))).comp (φ.h₀ (e k)).continuous
  refine Topology.IsQuotientMap.of_comp hcont (continuous_sigmaPointMap f) ?_
  have he : sigmaPointMap f ∘ p = g.base ∘ (sigmaMk fun k ↦ Spec (R k)) := by
    refine funext fun ⟨k, y⟩ ↦ ?_
    have hw : (𝒰.f (φ.s₀ (e k))) ((φ.h₀ (e k)) y) = (𝒱.f (e k)) y :=
      congrFun (congrArg (fun m : 𝒱.cover.X (e k) ⟶ T ↦ (⇑m : _ → _)) (φ.w₀ (e k))) y
    refine hw.trans ?_
    rw [Function.comp_apply, sigmaMk_mk, hg, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  rw [he]
  exact hgq.comp (sigmaMk _).isQuotientMap

/-- The members of an fpqc covering are flat and jointly surjective. -/
private theorem jointly_surjective_and_flat_of_mem_fpqcPrecoverage {I : Type v} {T : Scheme.{u}}
    {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ T}
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T) :
    (∀ t : T, ∃ i, t ∈ Set.range (f i)) ∧ ∀ i, Flat (f i) :=
  (Scheme.ofArrows_mem_precoverage_iff (P := (@Flat : MorphismProperty Scheme.{u}))).mp hf.2

/-- The map from the topological sum of the sources of an fpqc covering to its target is a quotient
map. See also [SGA, 1 VIII 4.3]. -/
@[sga "1 IX 2.2" "Submersivity"]
theorem isQuotientMap_sigma_of_mem_fpqcPrecoverage {I : Type v} {T : Scheme.{u}}
    (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ T)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T) :
    Topology.IsQuotientMap (fun p : Σ i, (X i : Type u) ↦ (f p.1) p.2) := by
  classical
  have hjs := (jointly_surjective_and_flat_of_mem_fpqcPrecoverage hf).1
  have hbc {Z : Scheme.{u}} (q : Z ⟶ T) :
      Presieve.ofArrows (fun i ↦ pullback (f i) q) (fun i ↦ pullback.snd (f i) q) ∈
        Scheme.fpqcPrecoverage Z :=
    Precoverage.mem_coverings_of_isPullback f hf q _ (fun i ↦ pullback.fst (f i) q)
      (fun i ↦ (IsPullback.of_hasPullback (f i) q).flip)
  refine (Topology.isQuotientMap_iff _).mpr
    ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hs ↦ ?_,
      fun hs ↦ hs.preimage (continuous_sigmaPointMap f)⟩,
      fun t ↦ let ⟨i, x, hx⟩ := hjs t; ⟨⟨i, x⟩, hx⟩⟩
  · let 𝒲 := T.affineCover
    refine 𝒲.isOpenCover_opensRange.isOpen_iff_inter.mpr fun k ↦ ?_
    rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
    refine (𝒲.f k).isOpenEmbedding.isOpenMap _ ?_
    have hqm := isQuotientMap_sigmaPointMap_of_isAffine
      (fun i ↦ pullback (f i) (𝒲.f k)) (fun i ↦ pullback.snd (f i) (𝒲.f k)) (hbc (𝒲.f k))
    refine hqm.isCoinducing.isOpen_preimage.mp ?_
    have he : sigmaPointMap (fun i ↦ pullback.snd (f i) (𝒲.f k)) ⁻¹' ((𝒲.f k) ⁻¹' s) =
        (fun p : Σ i, ↥(pullback (f i) (𝒲.f k)) ↦
          (⟨p.1, (pullback.fst (f p.1) (𝒲.f k)) p.2⟩ : Σ i, (X i : Type u))) ⁻¹'
          (sigmaPointMap f ⁻¹' s) := by
      refine Set.ext fun ⟨i, z⟩ ↦ ?_
      have : (𝒲.f k) ((pullback.snd (f i) (𝒲.f k)) z) =
          (f i) ((pullback.fst (f i) (𝒲.f k)) z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      simp only [Set.mem_preimage, sigmaPointMap, this]
    exact he ▸ hs.preimage (continuous_sigma fun i ↦
      (continuous_sigmaMk (σ := fun i ↦ (X i : Type u)) (i := i)).comp
        (pullback.fst (f i) (𝒲.f k)).continuous)

/-- Let `{f i : X i ⟶ T}` be an fpqc covering. Opens `W i` of `X i` whose preimages in
`X i ×[T] X j` agree are the preimages of a unique open of `T`. See also [SGA, 1 VIII 4.4]. -/
@[stacks 03N0]
theorem existsUnique_isOpen_preimage_eq_of_mem_fpqcPrecoverage {I : Type v} {T : Scheme.{u}}
    (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ T)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T)
    (W : ∀ i, (X i).Opens)
    (hW : ∀ i j, pullback.fst (f i) (f j) ⁻¹ᵁ W i = pullback.snd (f i) (f j) ⁻¹ᵁ W j) :
    ∃! V : T.Opens, ∀ i, f i ⁻¹ᵁ V = W i := by
  let q (p : Σ i, (X i : Type u)) : T := (f p.1) p.2
  have hq : Topology.IsQuotientMap q := isQuotientMap_sigma_of_mem_fpqcPrecoverage X f hf
  let W' : Set (Σ i, (X i : Type u)) := {p | p.2 ∈ W p.1}
  have hsat (p p' : Σ i, (X i : Type u)) (hpp' : q p = q p') (hp : p ∈ W') : p' ∈ W' := by
    obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback p.2 p'.2 hpp'
    have h : z ∈ pullback.fst (f p.1) (f p'.1) ⁻¹ᵁ W p.1 := by
      rw [Scheme.Hom.mem_preimage, hz]
      exact hp
    rwa [hW, Scheme.Hom.mem_preimage, hz'] at h
  have hpre : q ⁻¹' (q '' W') = W' :=
    Set.Subset.antisymm (fun p ⟨p', hp', h⟩ ↦ hsat p' p h hp') (Set.subset_preimage_image q W')
  have hopen : IsOpen (q '' W') := by
    rw [← hq.isCoinducing.isOpen_preimage, hpre]
    exact isOpen_sigma_iff.mpr fun i ↦ (W i).2
  refine ⟨⟨q '' W', hopen⟩, fun i ↦ TopologicalSpace.Opens.ext
    (Set.ext fun x ↦ Set.ext_iff.mp hpre ⟨i, x⟩), fun V hV ↦ TopologicalSpace.Opens.ext ?_⟩
  change (V : Set T) = q '' W'
  rw [← Set.image_preimage_eq (V : Set T) hq.surjective]
  exact congrArg (q '' ·) (Set.ext fun p ↦ SetLike.ext_iff.mp (hV p.1) p.2)

/-- The members of an fpqc covering are jointly surjective. -/
theorem fpqc_jointly_surjective {Y : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ Y)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage Y) :
    ∀ y : Y, ∃ i, y ∈ Set.range (f i) :=
  (jointly_surjective_and_flat_of_mem_fpqcPrecoverage hf).1

end AlgebraicGeometry
