/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/SpecialCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties

/-!
# Quasi-compact algebraic spaces have an affine atlas

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`: an
  algebraic space is quasi-compact if and only if it has a surjective étale morphism from an affine
  scheme.

## References

* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A quasi-compact scheme in the big fppf site over `S` has a surjective étale morphism from an
affine scheme in the site. -/
private theorem exists_affine_etale_surjective_of_compactSpace
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
    (_ : CompactSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    ∃ (V : BigFppfOver B S hS) (g : V ⟶ U), IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map g) ∧
      Etale ((BigFppfOver.toScheme B S hS).map g) := by
  let T : Scheme := (BigFppfOver.toScheme B S hS).obj U
  let 𝒰 : T.OpenCover := T.affineCover.finiteSubcover
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite T.affineCover.finiteSubcover.I₀)
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (T.affineCover.X _))
  let a : ∐ 𝒰.X ⟶ T := Sigma.desc 𝒰.f
  have hA : (∐ 𝒰.X).size < B.cutoff :=
    Scheme.size_sigmaObj_lt B.aleph0_lt_cutoff B.aleph0_lt_cutoff_cof Cardinal.mk_le_aleph0 𝒰.X
      fun i ↦ Scheme.size_lt_of_isOpenImmersion (𝒰.f i) U.left.property
  let a' : B.obj hA ⟶ U.left := B.inclusion.preimage a
  have ha' : B.inclusion.map a' = a := B.inclusion.map_preimage (X := B.obj hA) (Y := U.left) a
  refine ⟨Over.mk (a' ≫ U.hom), Over.homMk a', inferInstanceAs (IsAffine (∐ 𝒰.X)), ?_, ?_⟩
  · change Surjective (B.inclusion.map a')
    exact ha' ▸ Surjective.sigmaDesc_of_union_range_eq_univ 𝒰.iUnion_range
  · change Etale (B.inclusion.map a')
    exact ha' ▸ Etale.sigmaDesc _

/-- **Stacks 03H6.** An algebraic space is quasi-compact if and only if it has a surjective étale
morphism from an affine scheme. -/
@[stacks 03H6]
theorem isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (_hF : IsAlgebraicSpace B S hS F) :
    IsQuasiCompactSpace B S hS F ↔
      ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F),
        IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
          (MorphismProperty.inverseImage
            (@Surjective.{u} : MorphismProperty Scheme.{u})
            (BigFppfOver.toScheme B S hS)).presheaf f ∧
          IsEtale B S hS f := by
  constructor
  · rintro ⟨U, f, hcompact, hsurj, hetale⟩
    obtain ⟨V, g, hV, hgs, hge⟩ := exists_affine_etale_surjective_of_compactSpace B S hS U hcompact
    have := surjective_isStableUnderComposition.{u}
    have : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
      MorphismProperty.IsStableUnderComposition.inverseImage _
    refine ⟨V, yoneda.map g ≫ f, hV, MorphismProperty.comp_mem _ _ _
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ g).2 hgs) hsurj,
      fun W φ hφ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := yoneda.map_surjective φ
    have hj := (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ j).1 hφ
    have hjg := (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS @Etale.{u} (j ≫ g)).2
      (by rw [Functor.map_comp]; exact MorphismProperty.comp_mem _ _ _ hj hge)
    simpa only [Functor.map_comp, Category.assoc] using hetale W (yoneda.map (j ≫ g)) hjg
  · rintro ⟨U, f, hU, hsurj, hetale⟩
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
    exact ⟨U, f, inferInstance, hsurj, hetale⟩

end AlgebraicGeometry.Space

end
