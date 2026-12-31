/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosedAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedFieldBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace

/-!
# Universally closed morphisms to an affine scheme

Let `W ⟶ V` be a universally closed morphism from an algebraic space to an affine scheme. Then `W`
is quasi-compact. This is the affine case of Stacks 04XW.

## References

* [Stacks Project, Tag 04XW](https://stacks.math.columbia.edu/tag/04XW)
* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03IS](https://stacks.math.columbia.edu/tag/03IS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `h : W ⟶ V` be a universally closed morphism from an algebraic space to a scheme. The fibres
of `|h|` are quasi-compact. -/
private theorem isCompact_preimage_singleton_of_universallyClosed {V : BigFppfOver B S hS}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W) (h : W ⟶ yoneda.obj V)
    (hh : UniversallyClosed B S hS h) (v : points B S hS (yoneda.obj V)) :
    IsCompact (pointsMap B S hS W h ⁻¹' {v}) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep v
  let V' : BigFppfOver B S hS := p.siteObject
  let g : yoneda.obj V' ⟶ yoneda.obj V := yonedaEquiv.symm p.value
  have hV' : IsAlgebraicSpace B S hS (yoneda.obj V') := isAlgebraicSpace_yoneda B S hS V'
  have hsub : Subsingleton (points B S hS (yoneda.obj V')) :=
    have : Subsingleton ((BigFppfOver.toScheme B S hS).obj V') :=
      inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
    (injective_pointsToScheme B S hS V').subsingleton
  have : CompactSpace (points B S hS (pullback g h)) :=
    compactSpace_points_of_universallyClosed_of_subsingleton_base B S hS V' p.carrier
      p.contained (𝟙 _) hsub
      (isAlgebraicSpace_pullback B S hS g h hV' hW (isAlgebraicSpace_yoneda B S hS V))
      (pullback.fst g h) (universallyClosed_pullback B S hS h g hh)
  have : CompactSpace (points B S hS (pullback h g)) :=
    (pointsMap_surjective_of_isIso B S hS (pullbackSymmetry g h).hom).compactSpace
      (continuous_pointsMap B S hS _)
  rw [show pointsMap B S hS W h ⁻¹' {p.class B S hS (yoneda.obj V)} = setFibre B S hS h p from rfl,
    ← range_pointsMap_fst_fieldFibre B S hS h p]
  exact isCompact_range (continuous_pointsMap B S hS _)

/-- Let `W ⟶ V` be a universally closed morphism from an algebraic space to an affine scheme. Then
`W` is quasi-compact. -/
theorem isQuasiCompactSpace_of_universallyClosed_of_isAffine
    (V : BigFppfOver B S hS) (hVaff : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (hV : IsAlgebraicSpace B S hS (yoneda.obj V)) (h : W ⟶ yoneda.obj V)
    (hh : UniversallyClosed B S hS h) :
    IsQuasiCompactSpace B S hS W := by
  refine isQuasiCompactSpace_of_compactSpace_points B S hS hW ?_
  have : CompactSpace (points B S hS (yoneda.obj V)) := compactSpace_points_yoneda B S hS V
  have hproper : IsProperMap (pointsMap B S hS W h) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨continuous_pointsMap B S hS h, isClosed_of_universallyClosed B S hS hV h hh,
        isCompact_preimage_singleton_of_universallyClosed B S hS hW h hh⟩
  exact ⟨by simpa using hproper.isCompact_preimage (K := Set.univ) isCompact_univ⟩

end AlgebraicGeometry.Space

end
