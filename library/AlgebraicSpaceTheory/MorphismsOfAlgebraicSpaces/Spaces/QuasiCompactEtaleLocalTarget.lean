/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactEtaleLocalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-compactness is étale local on the target

A morphism of algebraic spaces is quasi-compact if its base change along some surjective étale
morphism from a scheme is quasi-compact.

## References

* [Stacks Project, Tag 03KG](https://stacks.math.columbia.edu/tag/03KG)
* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
* [Stacks Project, Tag 03FR](https://stacks.math.columbia.edu/tag/03FR)
* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 03WT](https://stacks.math.columbia.edu/tag/03WT)
* [Stacks Project, Tag 040W](https://stacks.math.columbia.edu/tag/040W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `t : T ⟶ U` be an open surjective morphism of schemes with `U` quasi-compact. Then some
quasi-compact open subset of `T` maps onto `U`. -/
theorem exists_isCompact_opens_image_eq_univ {T U : Scheme.{u}} (t : T ⟶ U)
    [CompactSpace U] (hopen : IsOpenMap t.base) (hsurj : Function.Surjective t.base) :
    ∃ W : T.Opens, IsCompact (W : Set T) ∧ t.base '' (W : Set T) = Set.univ := by
  classical
  have hopens : ∀ i, IsOpen (t.base '' ((T.affineCover.f i).opensRange : Set T)) := fun i ↦
    hopen _ (T.affineCover.f i).opensRange.isOpen
  have huniv : (Set.univ : Set U) ⊆
      ⋃ i, t.base '' ((T.affineCover.f i).opensRange : Set T) := by
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    exact Set.mem_iUnion.2 ⟨T.affineCover.idx x, ⟨x, T.affineCover.covers x, rfl⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopens huniv
  have hset : ((⨆ i ∈ s, (T.affineCover.f i).opensRange : T.Opens) : Set T) =
      ⋃ i ∈ s, ((T.affineCover.f i).opensRange : Set T) := by simp
  refine ⟨⨆ i ∈ s, (T.affineCover.f i).opensRange, ?_, ?_⟩
  · rw [hset]
    refine s.finite_toSet.isCompact_biUnion fun i _ ↦ ?_
    exact isCompact_range (Scheme.Hom.continuous (T.affineCover.f i))
  · rw [hset, Set.image_iUnion₂]
    exact Set.eq_univ_of_univ_subset hs

namespace Space

add_to_stacks 03KG "part (3) implies part (1)"
  AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace_pullback_affine

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : X ⟶ Y`, let `Z ⟶ Y` be a morphism and `Z' ⟶ Z` a surjective one. If `Z' ×_Y X` is
quasi-compact, then so is `Z ×_Y X`. -/
theorem isQuasiCompactSpace_pullback_of_isSurjective
    {X Y Z Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y) (u : Z' ⟶ Z)
    {g' : Z' ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (hZ' : IsAlgebraicSpace B S hS Z')
    (hu : IsSurjective B S hS u) (hg : u ≫ g = g')
    (h : IsQuasiCompactSpace B S hS (pullback g' f)) :
    IsQuasiCompactSpace B S hS (pullback g f) := by
  subst hg
  have hbot : IsPullback (pullback.snd g f) (pullback.fst g f) f g :=
    (IsPullback.of_hasPullback g f).flip
  have htop : IsPullback (pullback.snd (u ≫ g) f) (pullback.fst (u ≫ g) f) f (u ≫ g) :=
    (IsPullback.of_hasPullback (u ≫ g) f).flip
  exact IsQuasiCompactSpace.of_isSurjective B S hS
    (isAlgebraicSpace_pullback B S hS (u ≫ g) f hZ' hX hY)
    (isAlgebraicSpace_pullback B S hS g f hZ hX hY)
    (surjective_pointsMap_of_isPullback B S hS (IsPullback.of_right' htop hbot).flip hu) h

/-- Let `V ⟶ Y` be a surjective étale morphism from a scheme and `U ⟶ Y` a morphism from a
scheme. Then there is a surjective étale morphism of schemes `T ⟶ U` such that `T ⟶ Y` factors
through `V`. -/
private theorem exists_etale_surjective_comp_eq
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (U V : BigFppfOver B S hS) (g : yoneda.obj U ⟶ Y) (φ : yoneda.obj V ⟶ Y)
    (hsurj : IsSurjective B S hS φ) (hφ : IsEtale B S hS φ) :
    ∃ (T : BigFppfOver B S hS) (τ : T ⟶ U) (w : yoneda.obj T ⟶ yoneda.obj V),
      Surjective ((BigFppfOver.toScheme B S hS).map τ) ∧
      Etale ((BigFppfOver.toScheme B S hS).map τ) ∧ yoneda.map τ ≫ g = w ≫ φ := by
  let H := BigFppfOver.toScheme B S hS
  have := isMultiplicative_presheaf_surjective B S hS
  have := isMultiplicative_presheaf_etale B S hS
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have : (MorphismProperty.inverseImage @Surjective.{u} H).IsStableUnderBaseChange :=
    MorphismProperty.inverseImage_isStableUnderBaseChange _ _
  have : (MorphismProperty.inverseImage @Etale.{u} H).IsStableUnderBaseChange :=
    MorphismProperty.inverseImage_isStableUnderBaseChange _ _
  have hφS := (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V φ).mpr hsurj
  have hφE := (isEtale_iff_presheaf_of_yoneda B S hS φ).1 hφ
  have sq := IsPullback.of_hasPullback g φ
  obtain ⟨T, p, hpS, hpE⟩ := (isAlgebraicSpace_pullback B S hS g φ
    (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS V) hY).exists_atlas
  have htS := MorphismProperty.comp_mem _ p _ hpS
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq.flip hφS)
  have htE := MorphismProperty.comp_mem _ p _ hpE
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq.flip hφE)
  obtain ⟨τ, hτ⟩ := yoneda.map_surjective (p ≫ pullback.fst g φ)
  rw [← hτ] at htS htE
  exact ⟨T, τ, p ≫ pullback.snd g φ, MorphismProperty.of_relative_map (F := yoneda)
      (P := MorphismProperty.inverseImage @Surjective.{u} H) htS,
    (presheaf_yoneda_map_etale_iff B S hS τ).1 htE,
    by rw [hτ, Category.assoc, sq.w, Category.assoc]⟩

/-- Let `T ⟶ U` be a surjective étale morphism of schemes with `U` quasi-compact. Then there is an
open subscheme `A` of `T` that is quasi-compact and maps onto `U`. -/
private theorem exists_compactSpace_surjective_comp {T U : BigFppfOver B S hS} (τ : T ⟶ U)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    [hτ : Surjective ((BigFppfOver.toScheme B S hS).map τ)]
    [Etale ((BigFppfOver.toScheme B S hS).map τ)] :
    ∃ (A : BigFppfOver B S hS) (ι : A ⟶ T), CompactSpace ((BigFppfOver.toScheme B S hS).obj A) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map (ι ≫ τ)) := by
  let H := BigFppfOver.toScheme B S hS
  obtain ⟨W, hW, hWU⟩ :=
    exists_isCompact_opens_image_eq_univ (H.map τ) (H.map τ).isOpenMap hτ.surj
  obtain ⟨A, ι, hι, hrange, -⟩ := exists_restrict_bigFppfOver T W
  have : _root_.AlgebraicGeometry.IsOpenImmersion (H.map ι) := hι
  refine ⟨A, ι, ?_, ⟨fun y ↦ ?_⟩⟩
  · rw [← isCompact_univ_iff, (H.map ι).isOpenEmbedding.isEmbedding.isCompact_iff,
      Set.image_univ, hrange]
    exact hW
  · obtain ⟨x, hx, rfl⟩ := hWU.ge (Set.mem_univ y)
    obtain ⟨a, rfl⟩ := hrange.ge hx
    exact ⟨a, by rw [Functor.map_comp, Scheme.Hom.comp_apply]⟩

/-- Let `V ⟶ Y` be a surjective étale morphism from a scheme and `U ⟶ Y` a morphism from a
quasi-compact scheme. Then there is a surjective morphism `A ⟶ U` from a quasi-compact scheme such
that `A ⟶ Y` factors through `V`. -/
theorem exists_compactSpace_factoring_of_isSurjective_isEtale
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (U V : BigFppfOver B S hS)
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U))
    (g : yoneda.obj U ⟶ Y) (φ : yoneda.obj V ⟶ Y)
    (hsurj : IsSurjective B S hS φ) (hφ : IsEtale B S hS φ) :
    ∃ (A : BigFppfOver B S hS) (α : A ⟶ U) (w : yoneda.obj A ⟶ yoneda.obj V),
      CompactSpace ((BigFppfOver.toScheme B S hS).obj A) ∧
      IsSurjective B S hS (yoneda.map α) ∧
      yoneda.map α ≫ g = w ≫ φ := by
  obtain ⟨T, τ, w, hτS, hτE, hw⟩ :=
    exists_etale_surjective_comp_eq B S hS hY U V g φ hsurj hφ
  obtain ⟨A, ι, hA, hι⟩ := exists_compactSpace_surjective_comp B S hS τ
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have _ : (MorphismProperty.inverseImage @Surjective.{u}
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    MorphismProperty.inverseImage_isStableUnderBaseChange _ _
  refine ⟨A, ι ≫ τ, yoneda.map ι ≫ w, hA, isSurjective_of_presheafSurjective B S hS _
    (MorphismProperty.relative_map (F := yoneda)
      (P := MorphismProperty.inverseImage @Surjective.{u} (BigFppfOver.toScheme B S hS)) hι), ?_⟩
  simp only [Functor.map_comp, hw, Category.assoc]

/-- Let `F ⟶ G` be a quasi-compact morphism of algebraic spaces. If `G` is quasi-compact, then so is
`F`. -/
theorem isQuasiCompactSpace_source_of_isQuasiCompact
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hG : IsAlgebraicSpace B S hS G)
    (hGqc : IsQuasiCompactSpace B S hS G) {m : F ⟶ G} (hm : IsQuasiCompact B S hS m) :
    IsQuasiCompactSpace B S hS F :=
  isQuasiCompactSpace_of_iso B S hS (asIso (pullback.snd (𝟙 G) m)) (hm G hG hGqc (𝟙 G))

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces and `V ⟶ Y` a surjective étale morphism from a
scheme. If the projection `X ×_Y V ⟶ V` is quasi-compact, then so is `f`. -/
@[stacks 03KG "part (4) implies part (1)"]
theorem isQuasiCompact_of_surjectiveEtale_atlas
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (V : BigFppfOver B S hS) (φ : yoneda.obj V ⟶ Y)
    (hsurj : IsSurjective B S hS φ) (hφ : IsEtale B S hS φ)
    (h : IsQuasiCompact B S hS (pullback.snd f φ)) :
    IsQuasiCompact B S hS f := by
  refine isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS hX hY f fun U hU g ↦ ?_
  obtain ⟨A, α, w, hA, hα, hcomm⟩ :=
    exists_compactSpace_factoring_of_isSurjective_isEtale B S hS hY U V
      (have := hU; inferInstance) g φ hsurj hφ
  refine isQuasiCompactSpace_pullback_of_isSurjective B S hS f g (yoneda.map α)
    hX hY (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS A) hα hcomm ?_
  exact isQuasiCompactSpace_of_iso B S hS
    (pullbackSymmetry w (pullback.snd f φ) ≪≫ pullbackLeftPullbackSndIso f φ w ≪≫
      pullbackSymmetry f (w ≫ φ))
    (h (yoneda.obj A) (isAlgebraicSpace_yoneda B S hS A) (isQuasiCompactSpace_yoneda_obj B S hS hA)
      w)

end Space

end AlgebraicGeometry

end
