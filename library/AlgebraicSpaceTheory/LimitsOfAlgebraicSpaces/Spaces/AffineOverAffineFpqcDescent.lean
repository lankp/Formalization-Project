/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverAffineFpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.IndQuasiAffineFpqcSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FlatSurjectiveMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.IsomorphismLocusOnBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecGlobalFunctionsTerminalIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Affineness of an algebraic space from an affine base change along a morphism of affine schemes

Let `X ⟶ Spec A` be a morphism of algebraic spaces over `S` whose target is the presheaf
represented by an affine object of the big fppf site, let `Spec B ⟶ Spec A` be a quasi-compact
flat surjective morphism of affine objects of the site, and suppose the fibre product
`X ×_{Spec A} Spec B` is an affine algebraic space. Then `X` is an affine algebraic space.

This is the concluding step of the proof of Stacks 07SQ. Affineness of a morphism of algebraic
spaces is local on the base for the fpqc topology by Stacks 041Z, so affineness of
`X ⟶ Spec A` may be tested on the base change along the one-member fpqc covering
`{Spec B ⟶ Spec A}`; the base change there is the morphism `X ×_{Spec A} Spec B ⟶ Spec B`,
which is a morphism from an affine object of the site into a separated algebraic space and
therefore affine by Stacks 08GB, part (4). Affineness of `X` itself then follows from
affineness of `Spec A`.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target`: a
  morphism between two affine algebraic spaces is affine.

## Implementation notes

*Why the covering is taken between objects of the site rather than between spectra.* The
one-member covering of Stacks 041Z is tested by
`AlgebraicGeometry.Space.isAffineHom_of_isAffineHom_pullback_of_isFpqcSingleton`, whose
hypotheses are quasi-compactness, flatness and surjectivity of a morphism of algebraic spaces
over `S`. For the Yoneda image of a morphism of the site all three are read off the underlying
morphism of schemes, by `AlgebraicGeometry.Space.isQuasiCompact_yoneda_map_of_isAffineHom`,
`AlgebraicGeometry.Space.isFlat_yoneda_map` and
`AlgebraicGeometry.Space.isSurjective_yoneda_map`. The statement is therefore phrased for
objects of the big *affine* fppf category, and
`AlgebraicGeometry.Space.schemePointsUnit_comp_schemePointsMap_siteHom` is what moves a
morphism given between functors of points of schemes into that form, over a terminal base.

*The affineness of the base change.* It is used only through
`AlgebraicGeometry.Space.isAffineHom_of_affine_source_of_isAbsolutelySeparated`, which needs the
*target* to be separated; an affine algebraic space is separated by
`AlgebraicGeometry.Space.isAbsolutelySeparated_of_isAffineSpace`, so no hypothesis beyond
affineness of `Spec B` is needed.

Nothing here raises a compiler limit or disables a linter.

## References

* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 041Z](https://stacks.math.columbia.edu/tag/041Z)
* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
* [Stacks Project, Tag 03MQ](https://stacks.math.columbia.edu/tag/03MQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### Affineness of a morphism of affine algebraic spaces -/

include hZ

/-- **A morphism between two affine algebraic spaces is affine.** The source is the presheaf
represented by an affine object of the site, and the target, being affine, is separated, so
Stacks 08GB part (4) applies to the morphism read on that representing object. -/
theorem isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target
    {P G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (b : P ⟶ G)
    (hP : IsAffineSpace B S hS P) (hG : IsAffineSpace B S hS G) :
    IsAffineHom B S hS b := by
  obtain ⟨TP, hTP, ⟨e⟩⟩ := hP
  have hb : IsAffineHom B S hS (e.inv ≫ b) :=
    isAffineHom_of_affine_source_of_isAbsolutelySeparated B S hS hZ ⟨TP, hTP⟩ (e.inv ≫ b)
      (isAbsolutelySeparated_of_isAffineSpace B S hS hZ hG)
  have := isAffineHom_comp B S hS e.hom (e.inv ≫ b) (isAffineHom_of_isIso e.hom) hb
  rwa [Iso.hom_inv_id_assoc] at this

end AlgebraicGeometry.Space

end
