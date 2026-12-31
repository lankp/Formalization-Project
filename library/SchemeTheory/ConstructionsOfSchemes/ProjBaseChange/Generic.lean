/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjBaseChange/Generic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic

/-!
# Charts of a morphism of projective spectra, and isomorphisms on an open cover

The standard affine chart of the source of `AlgebraicGeometry.Proj.map` is the fibre product of the
source with the standard affine chart of the target. A morphism is an isomorphism if its base change
to each member of an open cover of the target is.

## Main results

* `DCAG.AlgebraicGeometry.ProjBaseChange.ι_comp_projMap`: If `ℬ₊ ≤ 𝒜₊.map ψ`, the restriction of
  `AlgebraicGeometry.Proj.map` to the domain of definition is
  `DCAG.AlgebraicGeometry.ProjTwistChain.mapHom`.
* `DCAG.AlgebraicGeometry.ProjBaseChange.awayι_comp_projMap`: On the standard chart `D₊(t)` of the
  source, `AlgebraicGeometry.Proj.map ψ` is the morphism of affine schemes given by `𝒜_{(s)} →
  ℬ_{(t)}`.
* `DCAG.AlgebraicGeometry.ProjBaseChange.isPullback_awayι_projMap`: The standard chart `D₊(ψ s)` of
  the source of `AlgebraicGeometry.Proj.map ψ` is the fibre product of the source with the standard
  chart `D₊(s)` of the target.
* `DCAG.AlgebraicGeometry.ProjBaseChange.isIso_of_isPullback_cover`: Let the images of the open
  immersions `g i` cover the target of a morphism. The morphism is an isomorphism if its base change
  along each `g i` is.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousIdeal HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.ProjBaseChange

universe u

section

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- If `ℬ₊ ≤ 𝒜₊.map ψ`, the restriction of `AlgebraicGeometry.Proj.map` to the domain of definition
is `DCAG.AlgebraicGeometry.ProjTwistChain.mapHom`. -/
theorem ι_comp_projMap (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ) :
    (mapDomain 𝒜 ℬ ψ).ι ≫ AlgebraicGeometry.Proj.map ψ hψ = mapHom 𝒜 ℬ ψ := by
  refine mapDomain_hom_ext 𝒜 ℬ ψ _ _ fun d hd f hf ↦ ?_
  rw [homOfLE_mapHom, ← Category.assoc, Scheme.homOfLE_ι, mapAwayHom,
    ← basicOpenToSpec_comp_awayι ℬ hd (mem_of_mem 𝒜 ℬ ψ hf), Category.assoc,
    AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd f hf]

/-- If `ℬ₊ ≤ 𝒜₊.map ψ`, the domain of definition is everything and
`DCAG.AlgebraicGeometry.ProjTwistChain.mapHom` is `AlgebraicGeometry.Proj.map`. -/
theorem mapHom_eq_projMap (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
    (hdom : mapDomain 𝒜 ℬ ψ = ⊤) :
    (Scheme.topIso _).inv ≫ (Scheme.isoOfEq _ hdom.symm).hom ≫ mapHom 𝒜 ℬ ψ =
      AlgebraicGeometry.Proj.map ψ hψ := by
  rw [← ι_comp_projMap 𝒜 ℬ ψ hψ, ← Category.assoc, ← Category.assoc]
  convert Category.id_comp (AlgebraicGeometry.Proj.map ψ hψ)
  rw [Category.assoc, Scheme.isoOfEq_hom_ι, ← Scheme.topIso_hom, Iso.inv_hom_id]

/-- On the standard chart `D₊(t)` of the source, `AlgebraicGeometry.Proj.map ψ` is the morphism of
affine schemes given by `𝒜_{(s)} → ℬ_{(t)}`. See also [EGA, II 2.8.1], [EGA, II 3.7.2]. -/
theorem awayι_comp_projMap (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
    {d : ℕ} (hd : 0 < d) {s : A} (hs : s ∈ 𝒜 d) {t : B} (ht : t ∈ ℬ d) (hst : ψ s = t)
    (θ : Away 𝒜 s →+* Away ℬ t)
    (hθ : ∀ (k : ℕ) (a : A) (ha : a ∈ 𝒜 (k • d)) (ha' : ψ a ∈ ℬ (k • d)),
      θ (Away.mk 𝒜 hs k a ha) = Away.mk ℬ ht k (ψ a) ha') :
    AlgebraicGeometry.Proj.awayι ℬ t ht hd ≫ AlgebraicGeometry.Proj.map ψ hψ =
      Spec.map (CommRingCat.ofHom θ) ≫ AlgebraicGeometry.Proj.awayι 𝒜 s hs hd := by
  subst hst
  have hθ' : θ = Away.map ψ s := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs x
    rw [hθ k a ha (ψ.map_mem ha), Away.map_mk]
  subst hθ'
  exact AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd s hs

/-- The standard chart `D₊(ψ s)` of the source of `AlgebraicGeometry.Proj.map ψ` is the fibre
product of the source with the standard chart `D₊(s)` of the target. -/
theorem isPullback_awayι_projMap (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
    {d : ℕ} (hd : 0 < d) {s : A} (hs : s ∈ 𝒜 d) {t : B} (ht : t ∈ ℬ d) (hst : ψ s = t)
    (θ : Away 𝒜 s →+* Away ℬ t)
    (hθ : ∀ (k : ℕ) (a : A) (ha : a ∈ 𝒜 (k • d)) (ha' : ψ a ∈ ℬ (k • d)),
      θ (Away.mk 𝒜 hs k a ha) = Away.mk ℬ ht k (ψ a) ha') :
    IsPullback (AlgebraicGeometry.Proj.awayι ℬ t ht hd) (Spec.map (CommRingCat.ofHom θ))
      (AlgebraicGeometry.Proj.map ψ hψ) (AlgebraicGeometry.Proj.awayι 𝒜 s hs hd) :=
  (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom θ))
    (AlgebraicGeometry.Proj.awayι ℬ t ht hd) (AlgebraicGeometry.Proj.awayι 𝒜 s hs hd)
    (AlgebraicGeometry.Proj.map ψ hψ)
    (awayι_comp_projMap 𝒜 ℬ ψ hψ hd hs ht hst θ hθ)
    (by
      rw [AlgebraicGeometry.Proj.opensRange_awayι, AlgebraicGeometry.Proj.opensRange_awayι,
        AlgebraicGeometry.Proj.map_preimage_basicOpen, hst])).flip

end

section gluing

variable {X Y : Scheme.{u}}

/-- Let the images of the open immersions `g i` cover the target of a morphism. The morphism is an
isomorphism if its base change along each `g i` is. -/
theorem isIso_of_isPullback_cover (f : X ⟶ Y) {ι : Type*} (V : ι → Y.Opens)
    (hV : ⨆ i, V i = ⊤) (Z : ι → Scheme.{u}) (g : ∀ i, Z i ⟶ Y)
    (hgi : ∀ i, IsOpenImmersion (g i)) (hgV : ∀ i, Set.range (g i).base = (V i : Set Y))
    (W : ι → Scheme.{u}) (p : ∀ i, W i ⟶ X) (q : ∀ i, W i ⟶ Z i)
    (h : ∀ i, IsPullback (p i) (q i) f (g i)) (hq : ∀ i, IsIso (q i)) :
    IsIso f := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme.{u}) V hV fun i ↦ ?_
  have _ := hgi i
  have _ := hq i
  rw [show V i = (g i).opensRange from TopologicalSpace.Opens.ext (hgV i).symm,
    (MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
      (morphismRestrictOpensRange f (g i)), MorphismProperty.isomorphisms.iff,
    show pullback.snd f (g i) = (h i).isoPullback.inv ≫ q i by
      rw [Iso.eq_inv_comp, IsPullback.isoPullback_hom_snd]]
  infer_instance

end gluing

end DCAG.AlgebraicGeometry.ProjBaseChange
