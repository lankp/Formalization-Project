/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleAtlasQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.LocalSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Quasi-separated spaces with an affine chart

Let `F` be an algebraic space over a scheme `S` with a surjective étale morphism `q : h_U ⟶ F` such
that `U` and `U ⨯ U` are affine.  Then `F` is quasi-separated over `S` if and only if `q` is
quasi-compact.

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiSeparatedOver_affineEtaleAtlas`,
  `AlgebraicGeometry.Space.isQuasiSeparatedOver_of_isQuasiCompact_affineEtaleAtlas`: the two
  implications.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isAffine_of_isQuasiCompact_atlas`: if `q` is
  quasi-compact, then so is every morphism from an affine scheme to `F`.
* `AlgebraicGeometry.Space.isAffine_prod_of_mapsTo_isAffineOpen`: `U ⨯ U` is affine if `U` is
  affine and maps to an affine open of `S`.
* `AlgebraicGeometry.Space.isQuasiSeparatedOver_of_mono`: a subobject of a presheaf that is
  quasi-separated over `S` is quasi-separated over `S`.

## References

* [Stacks Project, Tag 03W7](https://stacks.math.columbia.edu/tag/03W7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If `i` is a monomorphism and `f ≫ i` is quasi-compact, then `f` is quasi-compact. -/
theorem IsQuasiCompact.of_comp_mono {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (i : G ⟶ H) [Mono i] (h : IsQuasiCompact B S hS (f ≫ i)) :
    IsQuasiCompact B S hS f :=
  isQuasiCompact_of_isPullback B S hS
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 F) (snd := f) (f := f ≫ i) (g := i)
      ⟨by simp⟩) h

/-- If `f : F ⟶ G` is a monomorphism and `G` is quasi-separated over `S`, then `F` is
quasi-separated over `S`. -/
theorem isQuasiSeparatedOver_of_mono {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    [Mono f] (hG : IsQuasiSeparatedOver B S hS G) : IsQuasiSeparatedOver B S hS F := by
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_diag_prodLift (IsKernelPair.id_of_mono f)) hG

/-- A subfunctor of a presheaf that is quasi-separated over `S` is quasi-separated over `S`. -/
theorem isQuasiSeparatedOver_subfunctor {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsQuasiSeparatedOver B S hS F) (G : Subfunctor F) :
    IsQuasiSeparatedOver B S hS G.toFunctor :=
  isQuasiSeparatedOver_of_mono B S hS G.ι hF

/-- If the underlying scheme of an object `U` of the big fppf site of `S` is affine and maps to an
affine open of `S`, then that of `U ⨯ U` is affine. -/
theorem isAffine_prod_of_mapsTo_isAffineOpen (U : BigFppfOver B S hS)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (V : S.Opens) (hV : IsAffineOpen V)
    (himage : ∀ t : (BigFppfOver.toScheme B S hS).obj U, (B.inclusion.map U.hom) t ∈ V) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (U ⨯ U)) := by
  have hrange : Set.range (B.inclusion.map U.hom).base ⊆ Set.range V.ι := by
    rintro y ⟨t, rfl⟩
    exact ⟨⟨_, himage t⟩, rfl⟩
  let a : (BigFppfOver.toScheme B S hS).obj U ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι (B.inclusion.map U.hom) hrange
  have : IsAffine V.toScheme := hV
  have hinner : IsPullback a (𝟙 ((BigFppfOver.toScheme B S hS).obj U)) V.ι (a ≫ V.ι) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have : IsAffine (pullback V.ι (a ≫ V.ι)) :=
    .of_isIso (hinner.isoIsPullback _ _ (IsPullback.of_hasPullback V.ι (a ≫ V.ι))).inv
  have : IsAffine (pullback (B.inclusion.map U.hom) (B.inclusion.map U.hom)) := by
    rw [← IsOpenImmersion.lift_fac V.ι (B.inclusion.map U.hom) hrange]
    exact .of_isIso (pullbackRightPullbackFstIso V.ι (a ≫ V.ι) a).inv
  exact IsAffine.of_isIso
    (B.inclusion.mapIso (Over.prodLeftIsoPullback U U) ≪≫
      (Functor.map_isPullback B.inclusion (IsPullback.of_hasPullback U.hom U.hom)).isoIsPullback
        _ _ (IsPullback.of_hasPullback (B.inclusion.map U.hom)
          (B.inclusion.map U.hom))).hom

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If `q' : h_{U'} ⟶ F` is quasi-compact and `U` is affine, then the scheme that represents the
fibre product of `q'` with a representable `q : h_U ⟶ F` is quasi-compact. -/
private theorem compactSpace_pullback_of_isQuasiCompact
    (U U' : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F)
    (q' : yoneda.obj U' ⟶ F) (hrel : yoneda.relativelyRepresentable q)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) (hq' : IsQuasiCompact B S hS q') :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj (hrel.pullback q')) :=
  have : HasPullback q q' := functorCategoryHasLimitsOfShape.has_limit _
  compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
    ((hq' (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) q).of_iso B S hS
        ((hrel.isPullback' q').isoIsPullback _ _ (IsPullback.of_hasPullback q q')).symm)

/-- Let `F` be an algebraic space that is quasi-separated over `S`.  A surjective étale
`q : h_U ⟶ F` with `U` and `U ⨯ U` affine is quasi-compact. -/
theorem isQuasiCompact_of_isQuasiSeparatedOver_affineEtaleAtlas
    (hF : IsAlgebraicSpace B S hS F) (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hUU : IsAffine ((BigFppfOver.toScheme B S hS).obj (U ⨯ U)))
    (hQS : IsQuasiSeparatedOver B S hS F)
    (hqSurj : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqEtale : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    IsQuasiCompact B S hS q := by
  have hrel : yoneda.relativelyRepresentable q := hF.diagonal_representable.of_diag q
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hker : AlgebraicGeometry.QuasiCompact
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hrel)) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).1
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (isPullback_kernelPairToProd B S hS hrel) hQS)
  have hRcompact : CompactSpace
      ((BigFppfOver.toScheme B S hS).obj (hrel.pullback q)) := by
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj (U ⨯ U)) := hUU
    exact AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hrel))
  have hproj : AlgebraicGeometry.QuasiCompact
      ((BigFppfOver.toScheme B S hS).map (hrel.snd q)) :=
    quasiCompact_of_compactSpace_of_isAffine _ hU hRcompact
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS
    ((presheaf_inverseImage_iff_atlas_snd B S hS
      (@AlgebraicGeometry.QuasiCompact.{u}) q hrel U q hqSurj hqEtale).2 hproj)

/-- Every represented base change of a quasi-compact surjective étale morphism from an affine
scheme to an algebraic space is quasi-compact. -/
theorem presheafQuasiCompact_of_isQuasiCompact_affineEtaleAtlas
    (hF : IsAlgebraicSpace B S hS F) (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hq : IsQuasiCompact B S hS q)
    (hqSurj : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqEtale : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have hrel : yoneda.relativelyRepresentable q := hF.diagonal_representable.of_diag q
  have hRcompact := compactSpace_pullback_of_isQuasiCompact B S hS U U q q hrel hU hq
  exact (presheaf_inverseImage_iff_atlas_snd B S hS
    (@AlgebraicGeometry.QuasiCompact.{u}) q hrel U q hqSurj hqEtale).2
      (quasiCompact_of_compactSpace_of_isAffine _ hU hRcompact)

/-- An algebraic space `F` is quasi-separated over `S` if there is a quasi-compact surjective étale
`q : h_U ⟶ F` with `U` and `U ⨯ U` affine. -/
theorem isQuasiSeparatedOver_of_isQuasiCompact_affineEtaleAtlas
    (hF : IsAlgebraicSpace B S hS F) (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hUU : IsAffine ((BigFppfOver.toScheme B S hS).obj (U ⨯ U)))
    (hq : IsQuasiCompact B S hS q)
    (hqSurj : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqEtale : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    IsQuasiSeparatedOver B S hS F := by
  have hrel : yoneda.relativelyRepresentable q := hF.diagonal_representable.of_diag q
  have hR := compactSpace_pullback_of_isQuasiCompact B S hS U U q q hrel hU hq
  exact presheaf_diag_of_kernelPair B S hS _ hF.diagonal_representable (hrel.isPullback' q)
    hqSurj hqEtale (quasiCompact_of_compactSpace_of_isAffine _ hUU hR)

/-- Let `F` be an algebraic space with a quasi-compact surjective étale morphism from an affine
scheme.  Then every morphism from an affine scheme to `F` is quasi-compact. -/
theorem isQuasiCompact_of_isAffine_of_isQuasiCompact_atlas
    (hF : IsAlgebraicSpace B S hS F)
    (U₀ : BigFppfOver B S hS) (q₀ : yoneda.obj U₀ ⟶ F)
    (hU₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀))
    (hq₀ : IsQuasiCompact B S hS q₀)
    (hq₀surj : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q₀)
    (hq₀etale : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q₀)
    (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) :
    IsQuasiCompact B S hS q := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have hrel : yoneda.relativelyRepresentable q := hF.diagonal_representable.of_diag q
  have hcompact := compactSpace_pullback_of_isQuasiCompact B S hS U U₀ q q₀ hrel hU hq₀
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS
    ((presheaf_inverseImage_iff_atlas_snd B S hS
      (@AlgebraicGeometry.QuasiCompact.{u}) q hrel U₀ q₀ hq₀surj hq₀etale).2
        (quasiCompact_of_compactSpace_of_isAffine _ hU₀ hcompact))

end AlgebraicGeometry.Space
