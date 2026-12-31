/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/IndQuasiAffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.BaseChange

/-!
# The source of an ind-quasi-affine morphism

## Main results

* `AlgebraicGeometry.Scheme.IsQuasiAffine.of_isIndQuasiAffine`: a quasi-compact ind-quasi-affine
  scheme is quasi-affine.
* `AlgebraicGeometry.IsIndQuasiAffine.of_isOpenImmersion`,
  `AlgebraicGeometry.IsIndQuasiAffine.of_isAffineHom`: open subschemes of an ind-quasi-affine
  scheme, and schemes affine over it, are ind-quasi-affine.
* `AlgebraicGeometry.hasAffineProperty_isIndQuasiAffineHom`: a morphism to an affine scheme is
  ind-quasi-affine if and only if its source is, and this property is local on the target.

## References

* [Stacks Project, Tag 0AP6](https://stacks.math.columbia.edu/tag/0AP6)
* [Stacks Project, Tag 0AP7](https://stacks.math.columbia.edu/tag/0AP7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A quasi-compact ind-quasi-affine scheme is quasi-affine. -/
lemma Scheme.IsQuasiAffine.of_isIndQuasiAffine (Z : Scheme.{u}) [IsIndQuasiAffine Z]
    [CompactSpace Z] : Z.IsQuasiAffine :=
  have : (⊤ : Z.Opens).toScheme.IsQuasiAffine :=
    IsIndQuasiAffine.isQuasiAffine ⊤ (by simpa using isCompact_univ (X := Z))
  Scheme.IsQuasiAffine.of_isImmersion Z.topIso.inv

/-- A quasi-compact scheme with an open immersion into an ind-quasi-affine scheme is quasi-affine.
-/
lemma Scheme.IsQuasiAffine.of_isOpenImmersion_of_isIndQuasiAffine {X V : Scheme.{u}}
    [IsIndQuasiAffine V] (j : X ⟶ V) [IsOpenImmersion j] [CompactSpace X] : X.IsQuasiAffine :=
  have : (j.opensRange).toScheme.IsQuasiAffine :=
    IsIndQuasiAffine.isQuasiAffine j.opensRange (by simpa using isCompact_range j.continuous)
  Scheme.IsQuasiAffine.of_isImmersion j.isoOpensRange.hom

/-- A scheme with an open immersion into an ind-quasi-affine scheme is ind-quasi-affine. -/
lemma IsIndQuasiAffine.of_isOpenImmersion {X V : Scheme.{u}} [IsIndQuasiAffine V] (j : X ⟶ V)
    [IsOpenImmersion j] : IsIndQuasiAffine X := by
  refine ⟨fun W hW ↦ ?_⟩
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  exact Scheme.IsQuasiAffine.of_isOpenImmersion_of_isIndQuasiAffine (W.ι ≫ j)

/-- Let `W` and `V` be opens of a scheme.  If `V` is ind-quasi-affine, then so is `W ∩ V`, as an
open subscheme of `W`. -/
lemma IsIndQuasiAffine.opens_ι_preimage {X : Scheme.{u}} (W V : X.Opens)
    [IsIndQuasiAffine V.toScheme] : IsIndQuasiAffine (W.ι ⁻¹ᵁ V).toScheme :=
  IsIndQuasiAffine.of_isOpenImmersion ((X.restrictRestrictComm W V).hom ≫ (V.ι ⁻¹ᵁ W).ι)

/-- The source of an affine morphism into an ind-quasi-affine scheme is ind-quasi-affine. -/
lemma IsIndQuasiAffine.of_isAffineHom {Z Y : Scheme.{u}} (h : Z ⟶ Y) [IsAffineHom h]
    [IsIndQuasiAffine Y] : IsIndQuasiAffine Z := by
  refine ⟨fun W hW ↦ ?_⟩
  obtain ⟨K, hKc, hKo, hKsub, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (hW.image h.continuous) isOpen_univ (Set.subset_univ _)
  let Y₀ : Y.Opens := ⟨K, hKo⟩
  have : Y₀.toScheme.IsQuasiAffine := IsIndQuasiAffine.isQuasiAffine Y₀ hKc
  have hle : W ≤ h ⁻¹ᵁ Y₀ := fun x hx ↦ hKsub ⟨x, hx, rfl⟩
  have : IsAffineHom (h ∣_ Y₀) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (isPullback_morphismRestrict h Y₀).flip inferInstance
  have : (h ⁻¹ᵁ Y₀).toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isAffineHom (h ∣_ Y₀)
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  exact Scheme.IsQuasiAffine.of_isImmersion (Z.homOfLE hle)

/-- Let `Y` be affine, and let `S` generate the unit ideal of `Γ(Y, ⊤)`.  If the inverse images of
the opens `D(r)`, `r ∈ S`, are ind-quasi-affine, then so is the source of `f : X ⟶ Y`. -/
private lemma isIndQuasiAffine_of_span_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) {S : Set Γ(Y, ⊤)}
    (hS : Ideal.span S = ⊤)
    (hS' : ∀ r ∈ S, IsIndQuasiAffine (f ⁻¹ᵁ Y.basicOpen r).toScheme) : IsIndQuasiAffine X := by
  refine ⟨fun W hW ↦ ?_⟩
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  apply_fun Ideal.map ((W.ι ≫ f).appTop).hom at hS
  rw [Ideal.map_span, Ideal.map_top] at hS
  refine Scheme.IsQuasiAffine.of_span_eq_top _ _ hS ?_
  rintro _ ⟨r, hr, rfl⟩
  have hc : IsCompact (W.toScheme.basicOpen ((W.ι ≫ f).appTop r) : Set W.toScheme) := by
    simpa using isRetrocompact_basicOpen (X := W.toScheme) ((W.ι ≫ f).appTop r)
      isCompact_univ isOpen_univ
  have := hS' r hr
  have : IsIndQuasiAffine (W.ι ⁻¹ᵁ f ⁻¹ᵁ Y.basicOpen r).toScheme :=
    IsIndQuasiAffine.opens_ι_preimage W (f ⁻¹ᵁ Y.basicOpen r)
  rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.comp_preimage] at hc ⊢
  have : CompactSpace (W.ι ⁻¹ᵁ f ⁻¹ᵁ Y.basicOpen r).toScheme := isCompact_iff_compactSpace.mp hc
  exact Scheme.IsQuasiAffine.of_isIndQuasiAffine _

/-- Being ind-quasi-affine is an affine-local property of a morphism: over an affine target it says
that the source is an ind-quasi-affine scheme. -/
instance hasAffineProperty_isIndQuasiAffineHom :
    HasAffineProperty @IsIndQuasiAffineHom fun X _ _ _ ↦ IsIndQuasiAffine X where
  isLocal_affineProperty := by
    constructor
    · apply AffineTargetMorphismProperty.respectsIso_mk
      · rintro X Y Z e _ _ H
        have : IsIndQuasiAffine Y := H
        exact IsIndQuasiAffine.of_isAffineHom e.hom
      · exact fun _ _ _ ↦ id
    · intro X Y _ f r H
      have : IsIndQuasiAffine X := H
      change IsIndQuasiAffine _
      rw [Scheme.preimage_basicOpen_top]
      exact IsIndQuasiAffine.of_isOpenImmersion (X.basicOpen (f.appTop r)).ι
    · exact fun f S hS hS' ↦ isIndQuasiAffine_of_span_eq_top f hS fun r hr ↦ hS' ⟨r, hr⟩
  eq_targetAffineLocally' := by
    ext X Y f
    simp only [targetAffineLocally, Scheme.affineOpens, Set.coe_ofPred, Set.mem_ofPred_eq,
      Subtype.forall, isIndQuasiAffineHom_iff]

/-- The second projection of a fibre product with an ind-quasi-affine morphism is ind-quasi-affine.
-/
instance IsIndQuasiAffineHom.instPullbackSnd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsIndQuasiAffineHom f] : IsIndQuasiAffineHom (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g)
    inferInstance

end AlgebraicGeometry
